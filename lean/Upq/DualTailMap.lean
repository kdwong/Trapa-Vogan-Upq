import Upq.DualLiftZero
import Upq.DualRows
import Upq.CarriedPolynomial

/-! # The dual polynomial in the old coordinates -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)

def oldLift (d : ℕ) : (L.carried d).V →ₗ[ℂ] (M.omitAt 0).Bundle :=
  M.remainder 0 ∘ₗ F.dualLift hm d

theorem oldLift_apply (w : (L.carried d).V) (i : Fin n) :
    (M.omitAt 0).component i (F.oldLift hm d w) =
    F.layer.φ hm d (L.dualSlice d i w) := by
  rw [oldLift,comp_apply,M.remainder_apply,Fin.zero_succAbove,F.dualLift_old hm]

theorem oldLift_tensor (w : (L.carried d).V) :
    F.oldLift hm d w =
    (L.power d).tensorMap (M.omitAt 0) (F.layer.φ hm d) (L.outerDual d w) := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [F.oldLift_apply hm,tensor_component]
  rfl

theorem oldLift_Q (A : Order n) (z : ℝ) (w : (L.carried d).V) :
    A.Q (M.omitAt 0) z (F.oldLift hm d w) = F.oldLift hm d (A.carriedQ L d z w) := by
  rw [F.oldLift_tensor hm,F.oldLift_tensor hm,A.outer_Q]
  apply Order.tensor_Q
  intro i j v
  change M.E ((0 : Fin (n+1)).succAbove i) ((0 : Fin (n+1)).succAbove j) _ = _
  rw [Fin.zero_succAbove,Fin.zero_succAbove,F.layer.φ_old hm]

end HeadMap
end Space
end Upq.Angular
