import Upq.AwayProjection
import Upq.PrependRow

/-! # Moving the first row through a list of distinct labels -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {t : Fin n → ℝ} {w : List (Fin n)}

theorem front_step (η : Weight n) (b : ℤ) :
    frontWeight η (b+1) = frontWeight η b + box 0 := by
  funext i
  induction i using Fin.cases <;> simp [box]

namespace Space

def travel (M : Space (n+1)) (η : Weight n) (b : ℤ) (t : Fin n → ℝ) :
    List (Fin n) → Module.End ℂ M.V
  | [] => 1
  | j::w => M.travel η b t w * M.exchange (frontWeight η b) 0 j.succ (t j)

theorem travel_append (M : Space (n+1)) (η : Weight n) (b : ℤ) (t : Fin n → ℝ)
    (w w' : List (Fin n)) :
    M.travel η b t (w ++ w') = M.travel η b t w' * M.travel η b t w := by
  induction w with
  | nil => simp [travel]
  | cons j w ih => rw [List.cons_append,travel,ih,travel,mul_assoc]

theorem travel_weight (hm : M.Rational) (t : Fin n → ℝ) (w : List (Fin n)) {x : M.V}
    (hx : x ∈ M.weight (frontWeight η b)) :
    M.travel η b t w x ∈ M.weight (frontWeight η b) := by
  induction w generalizing x with
  | nil => exact hx
  | cons i w ih => exact ih (hm.exchange_stable _ _ _ hx)

theorem travel_equiv {N : Space (n+1)} (hm : M.Rational) (hn : N.Rational)
    (f : M.V →ₗ[ℂ] N.V) (he : ∀ i j v, N.E i j (f v) = f (M.E i j v))
    (t : Fin n → ℝ) (w : List (Fin n)) (x : M.V) :
    N.travel η b t w (f x) = f (M.travel η b t w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have h : N.exchange (frontWeight η b) 0 i.succ (t i) (f x) =
        f (M.exchange (frontWeight η b) 0 i.succ (t i) x) := by
      unfold exchange
      apply Hermitian.spectral_map
      intro v
      unfold raise
      split <;> simp only [hm.adjoint,hn.adjoint,Module.End.mul_apply,he]
    rw [travel,travel,Module.End.mul_apply,Module.End.mul_apply,h,ih]

end Space
end Upq.Angular
