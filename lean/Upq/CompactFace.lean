import Upq.AppendRow
import Upq.CompactRoots

/-! # The face at the minimum of the last coordinate -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}

structure Face (L : Space n) (M : Space (n+1)) (b : ℤ) where
  f : L.V →ₗ[ℂ] M.V
  isometry : ∀ x y, ⟪f x,f y⟫_ℂ = ⟪x,y⟫_ℂ
  old : ∀ (i j : Fin n) v, M.E i.castSucc j.castSucc (f v) = f (L.E i j v)
  last : ∀ v, M.E (Fin.last n) (Fin.last n) (f v) = (b : ℂ) • f v
  cross : ∀ (i : Fin n) v, M.E i.castSucc (Fin.last n) (f v) = 0

namespace Face
variable (F : Face L M b)
include F

theorem weight {γ : Weight n} {v : L.V} (hv : v ∈ L.weight γ) :
    F.f v ∈ M.weight (extendWeight γ b) := by
  intro i
  induction i using Fin.lastCases
  · rw [extend_last,F.last]
  · rw [extend_old,F.old,hv,map_smul]

theorem old_casimir (h : L.Rational) (h' : M.Rational) (γ : Weight n) (i j : Fin n)
    (v : L.V) :
    M.casimir (extendWeight γ b) i.castSucc j.castSucc (F.f v) = F.f (L.casimir γ i j v) := by
  simp only [casimir,raise,extend_old]
  split <;> simp only [h.adjoint,h'.adjoint,Module.End.mul_apply,F.old]

theorem old_exchange (h : L.Rational) (h' : M.Rational) (γ : Weight n) (i j : Fin n)
    (t : ℝ) (v : L.V) :
    M.exchange (extendWeight γ b) i.castSucc j.castSucc t (F.f v) = F.f (L.exchange γ i j t v) := by
  unfold exchange
  simp only [diff,extend_old]
  exact Hermitian.spectral_map _ _ _ F.f (F.old_casimir h h' γ i j) v

theorem new_second {γ : Weight n} (hb : ∀ i, b ≤ γ i) (i : Fin n) (t : ℝ) (v : L.V) :
    M.exchange (extendWeight γ b) i.castSucc (Fin.last n) t (F.f v) = F.f v := by
  apply M.exchange_fixed
  simp [raise,hb,F.cross]

theorem new_first (h' : M.Rational) {γ : Weight n} (hb : ∀ i, b ≤ γ i) (i : Fin n)
    (t : ℝ) {v : L.V} (hv : v ∈ L.weight γ) :
    M.exchange (extendWeight γ b) (Fin.last n) i.castSucc t (F.f v) = F.f v := by
  have he : extendWeight γ b (Fin.last n) ≤ extendWeight γ b i.castSucc := by simpa using hb i
  have hz : M.casimir (extendWeight γ b) (Fin.last n) i.castSucc (F.f v) = 0 := by
    rw [h'.casimir_of_ge he (F.weight hv),F.cross,map_zero]
  simpa using M.exchange_apply (extendWeight γ b) (Fin.last n) i.castSucc 0 t (F.f v)
    (by simp [hz,level])

end Face
end Upq.Angular.Space
