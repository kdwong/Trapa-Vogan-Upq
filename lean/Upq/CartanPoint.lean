import Upq.CartanHyperbolic

/-! # The Cartan map into the real unitary group -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

local notation "J" => unitarySignatureMatrix p q
local notation "e" => (finSumFinEquiv : Index p q ≃ _)
variable (p q) (t : Cartan (min p q))

def cartanMatrix : UnitaryMatrixLie p q :=
  (hyperbolic p q t).submatrix (e).symm (e).symm

theorem cartan_entries (i j : Index p q) :
    cartanMatrix p q t (e i) (e j) = boost p q t i j := by
  simp [cartanMatrix,hyperbolic]

theorem cartan_mul : cartanMatrix p q (-t) * cartanMatrix p q t = 1 := by
  rw [cartanMatrix,cartanMatrix,submatrix_mul_equiv,hyperbolic_mul,submatrix_one_equiv]

theorem cartan_conjugate :
    J * star (cartanMatrix p q t) * J = cartanMatrix p q (-t) := by
  rw [UnitaryMatrixCoordinates.BlockInductionCoordinates.signature_diagonal,star_eq_conjTranspose]
  ext i j
  obtain ⟨i,rfl⟩ := (e).surjective i
  obtain ⟨j,rfl⟩ := (e).surjective j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,conjTranspose_apply,cartan_entries,cartan_entries]
  cases i <;> cases j <;>
    simp [UnitarySection.row,boost,direction_neg,Real.cosh_neg,Real.sinh_neg,eq_comm,-Complex.ofReal_cosh,-Complex.ofReal_sinh] <;>
    split <;> simp_all [-Complex.ofReal_cosh,-Complex.ofReal_sinh]

def cartanPoint : RealGroup p q := by
  let U : (UnitaryMatrixLie p q)ˣ := ⟨cartanMatrix p q t,cartanMatrix p q (-t),
    mul_eq_one_comm.mp (cartan_mul p q t),cartan_mul p q t⟩
  refine ⟨U,?_⟩
  change star (cartanMatrix p q t) * J * cartanMatrix p q t = J
  have he := cartan_mul p q t
  rw [← cartan_conjugate] at he
  simpa only [← Matrix.mul_assoc,signature_mul,Matrix.one_mul,Matrix.mul_one] using
    congrArg (J * ·) he

theorem cartan_inv : (cartanPoint p q t)⁻¹ = cartanPoint p q (-t) :=
  Subtype.ext (Units.ext rfl)

theorem continuous_cartan : Continuous (cartanPoint p q) := by
  have hc : Continuous (cartanMatrix p q) := by
    have hd (i) : Continuous (fun u ↦ direction p q u i) := by
      unfold direction
      split <;> fun_prop
    apply continuous_matrix
    intro i j
    obtain ⟨i,rfl⟩ := (e).surjective i
    obtain ⟨j,rfl⟩ := (e).surjective j
    simp_rw [cartan_entries]
    cases i <;> cases j <;> simp only [boost] <;> split <;> fun_prop
  apply Continuous.subtype_mk
  exact Units.continuous_iff.mpr ⟨hc,hc.comp continuous_neg⟩

end Upq.Cartan
end
