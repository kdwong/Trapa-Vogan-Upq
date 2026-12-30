import AlgebraicFPP.SpectralMatrixCovariance

/-! Covariance with respect to specified compact matrix units. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

def AtUnit (E P : Matrix I I R) (i j : I) : Prop :=
  ∀ k l, comm (E i j) (P k l) =
    (if j = k then P i l else 0) - (if i = l then P k j else 0)

variable {E P Q : Matrix I I R} {i j : I}

theorem AtUnit.mul (hp : AtUnit E P i j) (hq : AtUnit E Q i j) :
    AtUnit E (P*Q) i j := by
  intro k l
  rw [Matrix.mul_apply,comm_sum]
  unfold AtUnit at hp hq
  simp only [comm_mul,hp,hq,sub_mul,mul_sub,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
  by_cases h : j = k <;> by_cases g : i = l <;>
    simp [h,g,Matrix.mul_apply] <;> abel

/-- Projection on the indicated set of rows. -/
def project (T : Finset I) (P : Matrix I I R) : Matrix I I R :=
  Matrix.of fun k l ↦ if k ∈ T then P k l else 0

theorem project_apply (T : Finset I) (P : Matrix I I R) (k l : I) :
    project T P k l = if k ∈ T then P k l else 0 := rfl

theorem AtUnit.project {T : Finset I} (h : AtUnit E P i j) (he : i ∈ T ↔ j ∈ T) :
    AtUnit E (MatrixUnit.project T P) i j := by
  intro k l
  simp only [project_apply]
  by_cases hk : k ∈ T
  · rw [if_pos hk,h]
    by_cases hj : j = k
    · simp [hj,hk,he.mpr (hj.symm ▸ hk)]
    simp [hj,hk]
  have hn : ¬(j = k ∧ i ∈ T) := by
    rintro ⟨e,hi⟩
    exact hk (e ▸ he.mp hi)
  by_cases hj : j = k
  · simp [hj,hk,show i ∉ T from fun hi ↦ hn ⟨hj,hi⟩,comm]
  simp [hj,hk,comm]

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
