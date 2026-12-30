import AlgebraicFPP.Symplectic.FibreMatrices

/-! The matrix algebra of a single eigenspace commutes with the
kernel of restriction to that eigenspace. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.PolarRestriction.Fibre
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} [Fintype I] [Fintype J] {w : I → ℝ} {x : ℝ}
  (e : J ≃ {i // w i = x})
local notation "A" => Matrix I I ℂ
local notation "B" => Matrix J J ℂ

theorem zero_at {V : A} (h : restrict e V = 0) {i j : I}
    (hi : w i = x) (hj : w j = x) : V i j = 0 := by
  have he := congrArg (fun M : B ↦ M (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)) h
  simpa [restrict] using he

theorem orthogonal {U V : A} (hu : Inside w x U) (hv : Supported w V)
    (h : restrict e V = 0) : ⁅U,V⁆ = 0 := by
  have hl : U * V = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : w k = x
    · by_cases hj : w j = x
      · rw [zero_at e h hk hj,mul_zero]
      · rw [hv k j (fun he ↦ hj (he.symm.trans hk)),mul_zero]
    rw [hu.2 k hk,zero_mul]
  have hr : V * U = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : w k = x
    · by_cases hi : w i = x
      · rw [zero_at e h hi hk,zero_mul]
      · rw [hv i k (fun he ↦ hi (he.trans hk)),zero_mul]
    rw [hu.1 k hk,mul_zero]
  rw [Ring.lie_def,hl,hr,sub_self]

end ClassicalFPP.PolarRestriction.Fibre
