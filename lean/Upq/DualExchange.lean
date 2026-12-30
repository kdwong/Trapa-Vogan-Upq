import Upq.DualWeight

/-! # Compact duality for the rank-one exchanges -/

noncomputable section
open LinearMap
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {γ : Weight n}

theorem diff_opposite (γ : Weight n) (i j : Fin n) :
    diff (opposite γ) i.rev j.rev = diff γ i j := by
  simp only [diff,opposite,Fin.rev_rev]
  rw [show -γ i - -γ j = -(γ i-γ j) by omega,Int.natAbs_neg]

theorem Rational.casimir_opposite (h : L.Rational) (i j : Fin n) {x : L.V}
    (hx : x ∈ L.weight γ) :
    L.reflected.casimir (opposite γ) i.rev j.rev x = L.casimir γ i j x := by
  rcases le_total (γ i) (γ j) with he|he
  · have hr : opposite γ j.rev ≤ opposite γ i.rev := by simpa [opposite] using he
    rw [h.reflect.casimir_of_le hr,h.casimir_of_ge he hx,Module.End.mul_apply]
    simp [reflected]
  · have hr : opposite γ i.rev ≤ opposite γ j.rev := by simpa [opposite] using he
    rw [h.reflect.casimir_of_ge hr (L.reflected_weight hx),h.casimir_of_le he]
    simp [reflected]

theorem Rational.exchange_opposite (h : L.Rational) (i j : Fin n) (t : ℝ)
    {x : L.V} (hx : x ∈ L.weight γ) :
    L.reflected.exchange (opposite γ) i.rev j.rev t x = L.exchange γ i j t x := by
  unfold exchange
  rw [diff_opposite]
  exact Hermitian.spectral_on (isSymmetric_adjoint_mul_self (L.raise γ i j))
    (isSymmetric_adjoint_mul_self (L.reflected.raise (opposite γ) i.rev j.rev))
    (eigenScalar (diff γ i j) t) (S := L.weight γ) (fun _ hw ↦ h.casimir_stable i j hw)
    LinearMap.id (fun _ hw ↦ h.casimir_opposite i j hw) hx

end Upq.Angular.Space
