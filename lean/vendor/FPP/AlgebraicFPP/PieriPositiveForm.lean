import ClassicalFPP.CompactOrthogonality
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Positive forms on compact multiplicity spaces and the adjoints of their coefficients. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

structure PositiveForm (V : Type) [AddCommGroup V] [Module ℂ V] where
  form : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  symm : form.IsSymm
  pos : ∀ x, x ≠ 0 → 0 < (form x x).re

namespace PositiveForm

variable (g : PositiveForm V) (h : PositiveForm W)

theorem nonneg (v : V) : 0 ≤ (g.form v v).re := by
  by_cases e : v = 0
  · simp [e]
  exact (g.pos v e).le

theorem eq_zero {v : V} (h : g.form v v = 0) : v = 0 := by
  by_contra hv
  have he := g.pos v hv
  rw [h,Complex.zero_re] at he
  exact lt_irrefl _ he

theorem separates {v w : V} (h : ∀ x, g.form x v = g.form x w) : v = w := by
  apply sub_eq_zero.mp
  apply g.eq_zero
  rw [map_sub,h,sub_self]

theorem norm_real (v : V) : g.form v v = ((g.form v v).re : ℂ) :=
  Complex.ext rfl ((Complex.conj_eq_iff_im.mp (g.symm.eq v v)).trans (Complex.ofReal_im _).symm)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem expansion : ∃ e : Fin (Module.finrank ℂ V) → V,
    (∀ i, e i ≠ 0) ∧ ∀ v, ∑ i, g.form (e i) v • e i = v := by
  letI : InnerProductSpace.Core ℂ V := positiveHermitianCore g.form g.symm g.pos
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  let e := stdOrthonormalBasis ℂ V
  exact ⟨e,fun i ↦ e.orthonormal.ne_zero i,e.sum_repr'⟩

theorem exists_adjoint (b : W →ₗ[ℂ] V) :
    ∃ c : V →ₗ[ℂ] W, ∀ y x, g.form (b y) x = h.form y (c x) := by
  obtain ⟨e,_,he⟩ := h.expansion
  let c := ∑ i, (g.form (b (e i))).smulRight (e i)
  refine ⟨c,fun y x ↦ ?_⟩
  conv_lhs => rw [← he y]
  simp only [c,map_sum,LinearMap.sum_apply,LinearMap.smulRight_apply,map_smul,
    map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ ↦ by rw [h.symm.eq,mul_comm]

def adjoint (b : W →ₗ[ℂ] V) : V →ₗ[ℂ] W := (g.exists_adjoint h b).choose

theorem adjoint_eq (b : W →ₗ[ℂ] V) (y : W) (x : V) :
    g.form (b y) x = h.form y (g.adjoint h b x) :=
  (g.exists_adjoint h b).choose_spec y x

theorem adjoint_zero : g.adjoint h 0 = 0 := by
  ext x
  apply h.separates
  intro y
  rw [← g.adjoint_eq]
  simp

end PositiveForm

end UnitaryPieri

end ClassicalFPP
