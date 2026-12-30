import Upq.PrependRow
import Upq.CompactRoots

/-! # The face at the maximum of the first coordinate -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}

structure HeadMap (L : Space n) (M : Space (n+1)) (b : ℤ) where
  f : L.V →ₗ[ℂ] M.V
  old : ∀ (i j : Fin n) v, M.E i.succ j.succ (f v) = f (L.E i j v)
  first : ∀ v, M.E 0 0 (f v) = (b : ℂ) • f v
  cross : ∀ (i : Fin n) v, M.E 0 i.succ (f v) = 0

namespace HeadMap
variable (F : HeadMap L M b)
include F

theorem weight {γ : Weight n} {v : L.V} (hv : v ∈ L.weight γ) :
    F.f v ∈ M.weight (frontWeight γ b) := by
  intro i
  induction i using Fin.cases
  · rw [front_zero,F.first]
  · rw [front_old,F.old,hv,map_smul]

theorem old_casimir (h : L.Rational) (h' : M.Rational) (γ : Weight n) (i j : Fin n)
    (v : L.V) :
    M.casimir (frontWeight γ b) i.succ j.succ (F.f v) = F.f (L.casimir γ i j v) := by
  simp only [casimir,raise,front_old]
  split <;> simp only [h.adjoint,h'.adjoint,Module.End.mul_apply,F.old]

theorem old_exchange (h : L.Rational) (h' : M.Rational) (γ : Weight n) (i j : Fin n)
    (t : ℝ) (v : L.V) :
    M.exchange (frontWeight γ b) i.succ j.succ t (F.f v) = F.f (L.exchange γ i j t v) := by
  unfold exchange
  simp only [diff,front_old]
  exact Hermitian.spectral_map _ _ _ F.f (F.old_casimir h h' γ i j) v

theorem head_first {γ : Weight n} (hb : ∀ i, γ i ≤ b) (i : Fin n) (t : ℝ) (v : L.V) :
    M.exchange (frontWeight γ b) 0 i.succ t (F.f v) = F.f v := by
  apply M.exchange_fixed
  simp [raise,hb,F.cross]

theorem head_second (h' : M.Rational) {γ : Weight n} (hb : ∀ i, γ i ≤ b) (i : Fin n)
    (t : ℝ) {v : L.V} (hv : v ∈ L.weight γ) :
    M.exchange (frontWeight γ b) i.succ 0 t (F.f v) = F.f v := by
  have he : frontWeight γ b i.succ ≤ frontWeight γ b 0 := by simpa using hb i
  have hz : M.casimir (frontWeight γ b) i.succ 0 (F.f v) = 0 := by
    rw [h'.casimir_of_ge he (F.weight hv),F.cross,map_zero]
  simpa using M.exchange_apply (frontWeight γ b) i.succ 0 0 t (F.f v)
    (by simp [hz,level])

end HeadMap
end Upq.Angular.Space
