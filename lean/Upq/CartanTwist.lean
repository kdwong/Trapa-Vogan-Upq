import Upq.CartanGraph

/-! # Independence of the lift for integral unitary weights -/

noncomputable section
open ClassicalFPP
open scoped ComplexConjugate Matrix
namespace Upq.Cartan
variable {p q : ℕ}
open scoped ComplexOrder
variable (g : RealGroup p q)

theorem lower_upper : lowerDet g = conj (upperDet g) * (matrix g).det := by
  rw [upper_lower,map_mul,Complex.conj_conj,mul_assoc]
  rw [Complex.conj_mul',det_norm]
  simp

theorem lower_one : lowerDet (1 : RealGroup p q) = 1 := by
  rw [lower_upper,upper_one,map_one,one_mul]
  exact Matrix.det_one

theorem lift_exists : ∃ z, Lift g z := by
  have hu : upperDet g ≠ 0 := by
    rw [upper_lower]
    exact mul_ne_zero ((map_ne_zero _).mpr (lower_unit g).ne_zero)
      (norm_ne_zero_iff.mp (by rw [det_norm]; norm_num))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (upperDet g * conj (lowerDet g))⁻¹
    (show 0 < 2 by decide)
  exact ⟨z,by rw [Lift,hz,inv_mul_cancel₀ (mul_ne_zero hu
    ((map_ne_zero _).mpr (lower_unit g).ne_zero))]⟩

/-- The ordinary vacuum scalar for r positive and s negative columns,
where r - s = a - b. -/
def correction (a b : ℤ) (r : ℕ) : ℂ :=
  upperDet g ^ (-a) * lowerDet g ^ (-b) * ((vacuumNorm g:ℂ)^2) ^ ((r:ℤ)-a)

namespace Lift
variable {g} {z : ℂ} (h : Lift g z)
include h

theorem nonzero : z ≠ 0 := by
  intro he
  simp [Lift,he] at h

theorem negative : conj z * lowerDet g = z * upperDet g := by
  have he := h.character 1
  rw [zpow_one] at he
  rw [lower_upper,← h.square,← mul_assoc,← map_mul,sq,← mul_assoc,Complex.conj_mul',he]
  simp

theorem cancel {a b : ℤ} {r s : ℕ} (hd : (r:ℤ)-s = a-b) :
    (z * upperDet g) ^ (-(a+b)) * z^r * (conj z)^s = correction g a b r := by
  let u := z * upperDet g
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by
    simpa [u] using (show ‖(z * upperDet g)^ (1:ℤ)‖ ≠ 0 by rw [h.character]; norm_num))
  have hn : conj z ≠ 0 := (map_ne_zero _).mpr h.nonzero
  have h₁ : u⁻¹ * z = (upperDet g)⁻¹ := by
    rw [show u = z * upperDet g from rfl,mul_inv_rev,mul_assoc,inv_mul_cancel₀ h.nonzero,mul_one]
  have h₂ : u⁻¹ * conj z = (lowerDet g)⁻¹ := by
    rw [show u = conj z * lowerDet g from h.negative.symm,mul_inv_rev,mul_assoc,
      inv_mul_cancel₀ hn,mul_one]
  change u ^ _ * _ * _ = _
  rw [correction,← h.norm,← Complex.mul_conj',zpow_neg (upperDet _),zpow_neg (lowerDet _),
    ← inv_zpow,← inv_zpow,← h₁,← h₂,mul_zpow u⁻¹ z,mul_zpow u⁻¹ (conj z),
    mul_zpow z (conj z),inv_zpow,inv_zpow,zpow_neg u,zpow_add₀ hu,mul_inv]
  have hr : z^r = z^a * z^((r:ℤ)-a) := by rw [← zpow_add₀ h.nonzero,show a+((r:ℤ)-a) = r by omega,zpow_natCast]
  have hs : conj z ^ s = conj z ^ b * conj z ^ ((r:ℤ)-a) := by
    rw [← zpow_add₀ hn,show b+((r:ℤ)-a) = s by omega,zpow_natCast]
  rw [hr,hs]
  ring

end Lift

end Upq.Cartan
end
