import Upq.Aq.DiagonalMoments
import Mathlib.LinearAlgebra.Trace

/-! # Additivity of finite characters from traces -/

noncomputable section
open Finset
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α : Type}
open LinearMap
variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Evaluate a product of shifted coordinate operators in its given order. -/
def operators (A : α → Module.End ℂ V) (l : Tests α) : Module.End ℂ V :=
  (l.map fun a ↦ A a.1 + a.2 • LinearMap.id).prod

def IsCharacter (A : α → Module.End ℂ V) (F : RingOf α) : Prop :=
  ∀ l, moment l F = trace ℂ _ (operators A l)

theorem operators_natural (A : α → Module.End ℂ U) (B : α → Module.End ℂ V)
    (i : U →ₗ[ℂ] V) (hi : ∀ a v, i (A a v) = B a (i v)) (l : Tests α) :
    (operators B l).comp i = i.comp (operators A l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun ih v
    simp only [operators,List.map_cons,List.prod_cons,Module.End.mul_apply,comp_apply,
      LinearMap.add_apply,LinearMap.smul_apply,id_apply,map_add,hi,map_smul]
    simp only [comp_apply,operators] at h
    rw [h]

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
private theorem split (i : U →ₗ[ℂ] V) (f : V →ₗ[ℂ] W)
    (hi : Function.Injective i) (hf : Function.Surjective f) (he : i.range = f.ker) :
    ∃ (r : V →ₗ[ℂ] U) (s : W →ₗ[ℂ] V), r.comp i = LinearMap.id ∧ f.comp s = LinearMap.id ∧
      i.comp r + s.comp f = LinearMap.id := by
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr hf)
  obtain ⟨g,hg⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  let r := g.comp (LinearMap.id - s.comp f)
  have hfs (w) : f (s w) = w := LinearMap.congr_fun hs w
  have hgi (u) : g (i u) = u := LinearMap.congr_fun hg u
  have hfi (u) : f (i u) = 0 := mem_ker.mp (he ▸ mem_range_self i u)
  refine ⟨r,s,?_,hs,?_⟩
  · ext u
    simp [r,hfi,hgi]
  ext v
  have hv : v - s (f v) ∈ i.range := by rw [he,mem_ker,map_sub,hfs,sub_self]
  obtain ⟨u,hu⟩ := hv
  simp only [r,comp_apply,LinearMap.sub_apply,LinearMap.add_apply,id_apply,← hu,hgi]
  exact eq_sub_iff_add_eq.mp hu

theorem exact_trace (i : U →ₗ[ℂ] V) (f : V →ₗ[ℂ] W)
    (hi : Function.Injective i) (hf : Function.Surjective f) (he : i.range = f.ker)
    {A : Module.End ℂ U} {B : Module.End ℂ V} {C : Module.End ℂ W}
    (h : B.comp i = i.comp A) (k : C.comp f = f.comp B) :
    trace ℂ _ B = trace ℂ _ A + trace ℂ _ C := by
  obtain ⟨r,s,hr,hs,hv⟩ := split i f hi hf he
  conv_lhs => rw [← LinearMap.id_comp B,← hv,add_comp,map_add]
  rw [LinearMap.comp_assoc,trace_comp_comm' _ i,LinearMap.comp_assoc,h,← LinearMap.comp_assoc,hr,
    LinearMap.id_comp,LinearMap.comp_assoc,← k,trace_comp_comm' _ s,LinearMap.comp_assoc,hs,
    LinearMap.comp_id]

theorem IsCharacter.add {A : α → Module.End ℂ U} {B : α → Module.End ℂ V}
    {C : α → Module.End ℂ W} {F H : RingOf α} (hA : IsCharacter A F) (hC : IsCharacter C H)
    (i : U →ₗ[ℂ] V) (f : V →ₗ[ℂ] W) (hi : Function.Injective i) (hf : Function.Surjective f)
    (he : i.range = f.ker) (h : ∀ a v, i (A a v) = B a (i v)) (k : ∀ a v, f (B a v) = C a (f v)) :
    IsCharacter B (F + H) := by
  intro l
  rw [map_add,hA l,hC l]
  exact (exact_trace i f hi hf he (operators_natural A B i h l) (operators_natural B C f k l)).symm

end Upq.Aq.Pf.WeylTensor
end
