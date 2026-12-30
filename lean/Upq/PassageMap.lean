import Upq.QuadraticExchange
import Upq.MiddleOpposition
import Upq.RadialPassages
import Upq.LowerEndpoints

/-! # The exchange product on the image of two lowering maps -/

noncomputable section
open LinearMap
namespace Upq.Angular.Order
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : Order n} {M : Space (n+1)} {x : Row} {j m : Fin (n+1)}
    {π : Fin n → Module.End ℂ V} {K D E : Module.End ℂ V}
    {Φ : V →ₗ[ℂ] M.V}
    (b : A.RadialBlocks π D E K A.ν (A.distance x.γ))
    (h : ∀ i v, M.casimir (A.adjoinAt x j m).γ j (j.succAbove i) (Φ v) = Φ (π i (K v)))
include b h

theorem RadialBlocks.exchange {i : Fin n} {t : Fin n → ℝ} (ht : 0 < t i + A.distance x.γ i)
    (v : V) :
    M.exchange (A.adjoinAt x j m).γ j (j.succAbove i) (t i) (Φ v) =
    Φ (radialStep π K (fun l ↦ t l + A.distance x.γ l) i v) := by
  rw [Space.quadratic_exchange (A.distance_eq x j m i) ht]
  · rw [step_apply,map_sub,map_smul,h]
  · rw [h,h,b.diagonal,map_smul]

theorem RadialBlocks.along {t : Fin n → ℝ} (ht : ∀ i, 0 < t i + A.distance x.γ i)
    (l : List (Fin n)) (v : V) :
    M.along (A.adjoinAt x j m).γ j t l (Φ v) =
      Φ (radialProduct π K (fun i ↦ t i + A.distance x.γ i) l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [Space.along_cons,Module.End.mul_apply,b.exchange h (t := t) (ht i),ih,
      radialProduct,Module.End.mul_apply]

theorem RadialBlocks.roundTrip (hr : 0 < x.radius)
    (ht : ∀ i, 0 < x.radius - A.ν i + A.distance x.γ i) (v : V) :
    A.roundTrip x j m M (Φ v) = Φ (A.radialReturn π K A.ν (A.distance x.γ) x.radius v) := by
  have hu (i) : 0 < x.radius + A.ν i + A.distance x.γ i :=
    by linarith [A.nonnegative i,A.distance_ge x.γ i]
  rw [Order.roundTrip,Module.End.mul_apply,b.along h (t := fun i ↦ x.radius-A.ν i) ht,
    b.along h (t := fun i ↦ x.radius+A.ν i) hu]
  rfl

end Upq.Angular.Order
