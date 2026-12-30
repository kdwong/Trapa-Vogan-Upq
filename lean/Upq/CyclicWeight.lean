import Upq.NoVanishing
import Upq.CyclicImage

/-! # Lemma 11.1. Cyclicity before division by the radical -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Order
variable {x : L.Bundle} {z : ℝ} {b : ℤ} {μ : ℂ}
open scoped Classical

theorem cyclic_weight (ha : A.Presents D) (hb : AtMost b D) (hl : L.Rational) (z : ℝ) :
    Hermitian.Generates (L.defining.weight A.γ) (L.K b) (A.P L z) := by
  apply Hermitian.generates (T := A.down L A.lowerEnd z * A.up L A.upperEnd z)
    (Space.K_symmetric hl b)
  · exact A.P_adjoint z hl
  · exact fun v hv ↦ Space.K_weight hl hv b
  · intro v hv
    rw [Module.End.mul_apply]
    exact A.down_weight A.lowerEnd z hl (A.up_weight A.upperEnd z hl hv)
  · intro v hv hk μ he
    rw [Module.End.mul_apply] at he
    exact no_joint_vector ha hb hv hk he

/-- A scalar shift does not change the invariant subspaces. -/
theorem cyclic_shift (ha : A.Presents D) (hb : AtMost b D) (hl : L.Rational)
    (z : ℝ) (c : ℂ) :
    Hermitian.Generates (L.defining.weight A.γ) (L.K b) (A.P L z - c • 1) := by
  intro S hs hK hP
  apply cyclic_weight ha hb hl z S hs hK
  intro v hv
  have hm := S.add_mem (hP v hv) (S.smul_mem c hv)
  rwa [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_add_cancel] at hm

end Order
end Upq.Angular
