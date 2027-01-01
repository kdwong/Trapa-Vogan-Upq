import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.HighestWeightLowering
import AlgebraicFPP.RationalLieComplement

/-! # Matching highest vectors for a connected reductive group -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped Classical
namespace Upq.Aq.Highest
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L U V : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

/-- Every invariant subspace has an invariant complement. -/
def Splits (A : L →ₗ⁅ℂ⁆ Module.End ℂ U) : Prop :=
  ∀ S : Submodule ℂ U, (∀ X x, x ∈ S → A X x ∈ S) →
    ∃ T, IsCompl S T ∧ ∀ X x, x ∈ T → A X x ∈ T

variable {A : L →ₗ⁅ℂ⁆ Module.End ℂ U} {B : L →ₗ⁅ℂ⁆ Module.End ℂ V}

private theorem project (h : Splits A) (S : Submodule ℂ U)
    (hs : ∀ X x, x ∈ S → A X x ∈ S) :
    ∃ π : Module.End ℂ U, (∀ x, π x ∈ S) ∧ (∀ x ∈ S, π x = x) ∧
      ∀ X x, π (A X x) = A X (π x) := by
  obtain ⟨T,ht,ha⟩ := h S hs
  refine ⟨S.projection T ht,fun _ ↦ (S.projectionOnto T ht _).property,
    fun _ hx ↦ Submodule.projection_apply_of_mem_left ht hx,?_⟩
  intro X x
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show x ∈ S ⊔ T by rw [ht.sup_eq_top]; trivial)
  rw [map_add,map_add,map_add,Submodule.projection_apply_of_mem_left ht hu,
    Submodule.projection_apply_of_mem_right ht hv,
    Submodule.projection_apply_of_mem_left ht (hs X _ hu),
    Submodule.projection_apply_of_mem_right ht (ha X _ hv),add_zero,add_zero]

/-- Project away the vertical part of an invariant relation and
extend from its first projection by complete reducibility. -/
theorem of_relation (ha : Splits A) (hb : Splits B) (S : Submodule ℂ (U × V))
    (hs : ∀ X x y, (x,y) ∈ S → (A X x,B X y) ∈ S)
    {u : U} {v : V} (hu : (u,v) ∈ S) (hv : ((0:U),v) ∉ S) :
    ∃ f : U →ₗ[ℂ] V, f u ≠ 0 ∧ ∀ X x, f (A X x) = B X (f x) := by
  let T := S.map (LinearMap.fst ℂ U V)
  let W := S.comap (LinearMap.inr ℂ U V)
  obtain ⟨π,hπ,hπ',h₁⟩ := project ha T (by
    rintro X _ ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨_,hs X _ _ h,rfl⟩)
  obtain ⟨r,hr,hr',h₂⟩ := project hb W (fun X y hy ↦ by
    change ((0:U),B X y) ∈ S
    simpa only [map_zero] using hs X 0 y hy)
  let q := LinearMap.id (R := ℂ) (M := V) - r
  have hh {x : U} {y z : V} (hy : (x,y) ∈ S) (hz : (x,z) ∈ S) : q y = q z := by
    rw [← sub_eq_zero,← map_sub]
    exact sub_eq_zero.mpr (hr' _ (show ((0:U),y-z) ∈ S by
      simpa only [Prod.mk_sub_mk,sub_self] using S.sub_mem hy hz)).symm
  choose g hg using show ∀ x, ∃ y, (π x,y) ∈ S from by
    intro x
    obtain ⟨⟨a,b⟩,hm,he⟩ := hπ x
    exact ⟨b,by rw [← he]; exact hm⟩
  let f : U →ₗ[ℂ] V :=
    { toFun x := q (g x)
      map_add' := fun x y ↦ by
        rw [← map_add]
        apply hh (hg _)
        rw [map_add]
        exact S.add_mem (hg x) (hg y)
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply,← map_smul]
        apply hh (hg _)
        rw [map_smul]
        exact S.smul_mem c (hg x) }
  refine ⟨f,?_,fun X x ↦ ?_⟩
  · have he : f u = q v := hh (hg u) (by rw [hπ' u ⟨_,hu,rfl⟩]; exact hu)
    rw [he]
    intro e
    exact hv (show v ∈ W from (sub_eq_zero.mp (show v - r v = 0 from e)).symm ▸ hr v)
  have he : f (A X x) = q (B X (g x)) := hh (hg _) (by rw [h₁]; exact hs X _ _ (hg x))
  rw [he]
  change B X (g x) - r (B X (g x)) = B X (g x - r (g x))
  rw [h₂,map_sub]

end Upq.Aq.Highest
end
