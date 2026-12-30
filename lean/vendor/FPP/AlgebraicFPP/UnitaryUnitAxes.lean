import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiniteMiddle

/-! An orthonormal eigenbasis for the signed split Gram matrix. -/
noncomputable section
open Matrix ClassicalFPP.UnitaryRows
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)
local notation "I" => Fin (p+q)

/-- The factor that makes both vectors of a paired plane unit
vectors. A one-dimensional unpaired summand needs no rescaling. -/
def axisFactor (a : d.DefiniteAxis) : ℂ :=
  if d.axisPaired a then (Real.sqrt ((2 : ℝ)⁻¹) : ℂ) else 1

theorem axisFactor_sq (a : d.DefiniteAxis) :
    d.axisFactor a * d.axisFactor a = if d.axisPaired a then (2 : ℂ)⁻¹ else 1 := by
  unfold axisFactor
  split
  · rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  exact one_mul _

variable (o : Fin (p+q) ≃ d.SplitSlot)

def unitAxis (a : d.DefiniteAxis) : I → ℂ := d.axisFactor a • d.axisColumn o a

theorem unitAxis_real (a : d.DefiniteAxis) (i : I) : star (d.unitAxis o a i) = d.unitAxis o a i := by
  change conj (d.unitAxis o a i) = _
  rw [unitAxis,Pi.smul_apply,smul_eq_mul,map_mul]
  have hu : conj (d.axisFactor a) = d.axisFactor a := by
    unfold axisFactor
    split <;> simp
  rw [hu]
  congr 1
  have he (j : Fin (p+q)) : conj ((Pi.single j (1 : ℂ) : I → ℂ) i) = (Pi.single j (1 : ℂ) : I → ℂ) i := by
    rw [Pi.single_apply]
    split <;> simp
  rw [axisColumn, Pi.add_apply, map_add, he]
  split
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, he]
    cases h : a.2.1 <;> simp [axisSign]
  simp

theorem unitAxis_support (a : d.DefiniteAxis) (i : I) (hi : (o i).1 ≠ a.1) :
    d.unitAxis o a i = 0 := by
  rw [unitAxis,Pi.smul_apply,d.column_support o a i hi,smul_zero]

theorem unitAxis_gram (hd : d.IsValid) (a : d.DefiniteAxis) :
    d.splitGram o *ᵥ d.unitAxis o a = axisSign a.2.1 • d.unitAxis o a := by
  rw [unitAxis,Matrix.mulVec_smul,(d.axis_gram o hd a).1,smul_comm]

theorem unitAxis_dot (hd : d.IsValid) (a b : d.DefiniteAxis) :
    d.unitAxis o a ⬝ᵥ d.unitAxis o b = if a = b then 1 else 0 := by
  have h := d.axis_dual_dot o hd a b
  rw [axisDual,smul_dotProduct,smul_eq_mul] at h
  simp only [unitAxis,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  by_cases he : a = b
  · subst b
    rw [← mul_assoc,d.axisFactor_sq]
    exact h
  rw [if_neg he] at h ⊢
  have hn : (if d.axisPaired a then (2 : ℂ)⁻¹ else 1) ≠ 0 := by split <;> norm_num
  rw [(mul_eq_zero.mp h).resolve_left hn,mul_zero,mul_zero]

end UnitaryBlockDatum

end ClassicalFPP
