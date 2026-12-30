import Upq.TraceResolution
import Upq.PolynomialMap
import Upq.QuadraticAdjoint

/-! # Self-adjointness on compact multiplicity spaces -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V} {L : Space n} {S : L.Bundle →ₗ[ℂ] V}

theorem auxiliary_adjoint {H : Sesqui V} (h : TensorPair.UnitAdjoint E sign H)
    (L : Space n) (z : ℝ) (R T : L.Bundle →ₗ[ℂ] V) :
    tracePair L.defining H (L.auxiliary E z R) T =
      tracePair L.defining H R (L.auxiliary E z T) := by
  rw [trace_tensor,trace_tensor]
  simp only [tracePair_apply,Space.columns,comp_apply,Space.auxiliary_apply]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact column_adjoint h (offset p n - z)
    (fun i ↦ R (L.insertAt i (stdOrthonormalBasis ℂ L.V a)))
    (fun i ↦ T (L.insertAt i (stdOrthonormalBasis ℂ L.V a)))

end Upq
