import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! Extension of an invariant linear functional from a finite-dimensional
stable subspace when the adjoints preserve the same subspace. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace ClassicalFPP.SectionTen

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : ∀ x, H x x = 0 → x = 0)

include hH in
/-- A sesquilinear form without isotropic vectors represents every
functional on each finite-dimensional subspace. -/
theorem represent_on_subspace (D : Submodule ℂ V) [FiniteDimensional ℂ D]
    (f : Module.Dual ℂ V) :
    ∃ v ∈ D, ∀ x ∈ D, H v x = f x := by
  let T : D →ₗ⋆[ℂ] Module.Dual ℂ D :=
    { toFun := fun v ↦ (H v.val).comp D.subtype
      map_add' := by intro x y; ext z; exact LinearMap.congr_fun (map_add H x.val y.val) z.val
      map_smul' := by
        intro z v
        apply LinearMap.ext
        intro x
        exact LinearMap.congr_fun (H.map_smulₛₗ z v.val) x.val }
  have hz : (LinearMap.range T).dualCoannihilator = ⊥ := by
    apply bot_unique
    intro x hx
    apply Subtype.ext
    exact hH x.val ((Submodule.mem_dualCoannihilator x).mp hx (T x) ⟨x,rfl⟩)
  have ht : LinearMap.range T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range T),
      hz,Submodule.dualAnnihilator_bot]
  obtain ⟨v,hv⟩ := (LinearMap.range_eq_top.mp ht) (f.comp D.subtype)
  exact ⟨v.val,v.property,fun x hx ↦ LinearMap.congr_fun hv ⟨x,hx⟩⟩

include hH in
/-- The representative of an invariant functional on a stable subspace
is fixed by all adjoints. Consequently its pairing with vectors of the
ambient space is invariant. -/
theorem extend_invariant_functional {ι : Type} (T : ι → Module.End ℂ V)
    (hadj : ∀ i, ∃ j, ∀ v w, H (T j v) w = H v (T i w))
    (D : Submodule ℂ V) [FiniteDimensional ℂ D] (hD : ∀ i, ∀ x ∈ D, T i x ∈ D)
    (f : Module.Dual ℂ V) (hf : ∀ i, ∀ x ∈ D, f (T i x) = f x) :
    ∃ g : Module.Dual ℂ V, (∀ x ∈ D, g x = f x) ∧ ∀ i x, g (T i x) = g x := by
  obtain ⟨v,hv,he⟩ := represent_on_subspace H hH D f
  refine ⟨H v,he,?_⟩
  intro i x
  obtain ⟨j,hj⟩ := hadj i
  have hz (w : V) (hw : w ∈ D) : H (T j v - v) w = 0 := by
    rw [map_sub,LinearMap.sub_apply,hj,he _ (hD i w hw),he _ hw,hf _ _ hw,sub_self]
  have hfix : T j v = v := sub_eq_zero.mp (hH _ (hz _ (D.sub_mem (hD j v hv) hv)))
  rw [← hj,hfix]

/-- Let a surjection intertwine a family of operators on two vector
spaces. A vector in the quotient admits an invariant linear functional
taking value one if every lift admits such a functional. -/
theorem invariant_functional_on_quotient {ι : Type} (T : ι → Module.End ℂ V)
    (S : ι → Module.End ℂ W) (r : V →ₗ[ℂ] W) (hs : Function.Surjective r)
    (hr : ∀ i x, r (T i x) = S i (r x)) (w : W)
    (h : ∀ v, r v = w → ∃ g : Module.Dual ℂ V, g v = 1 ∧ ∀ i x, g (T i x) = g x) :
    ∃ f : Module.Dual ℂ W, f w = 1 ∧ ∀ i x, f (S i x) = f x := by
  let D := Submodule.span ℂ {v : V | ∃ i x, v = T i x - x}
  let J := D.map r
  have hw : J.mkQ w ≠ 0 := by
    intro hzero
    obtain ⟨v,hv,he⟩ := (Submodule.Quotient.mk_eq_zero J).mp hzero
    obtain ⟨g,hg,hi⟩ := h v he
    have hker : D ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,x,rfl⟩
      change g (T i x - x) = 0
      rw [map_sub,hi,sub_self]
    exact one_ne_zero (hg.symm.trans (hker hv))
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  refine ⟨l.comp J.mkQ,hl,?_⟩
  intro i x
  obtain ⟨v,rfl⟩ := hs x
  have hm : S i (r v) - r v ∈ J :=
    ⟨T i v - v,Submodule.subset_span ⟨i,v,rfl⟩,by rw [map_sub,hr]⟩
  have he : J.mkQ (S i (r v)) = J.mkQ (r v) := by
    rw [← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero J).mpr hm
  exact congrArg l he

end ClassicalFPP.SectionTen
