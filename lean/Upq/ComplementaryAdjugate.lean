import Upq.FusedContinuity
import Upq.ComplementaryProduct

/-! # Polynomial continuation of the complementary exterior power identity -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {L : Space (n+1)} {u v : Weight (n+1)} {A : Order (n+1)}
namespace Order
variable {D : Rows} {i j : Fin (n+1)} {x : L.reflected.Bundle}

theorem complementary_adjugate (ha : A.Presents D) (hl : L.Rational)
    (hx : x ∈ L.reflected.defining.weight A.reflected.γ) (t : ℝ) :
    A.fused L.detInv (-t) (-1) n (L.detInv.hodge (L.backAux x)) =
    L.detInv.hodge (L.backAux (A.reflected.adjugate L.reflected t x)) := by
  have hc := A.fused_continuous L.detInv n (L.detInv.hodge (L.backAux x)) (-1)
  refine A.reflected.off_ext (hc.comp continuous_neg)
    (L.detInv.hodge.continuous_of_finiteDimensional.comp
      (L.backAux.continuous_of_finiteDimensional.comp
        (A.reflected.adjugate_cont L.reflected (continuous_const (y := x))))) ?_ t
  intro z hz
  have hy := L.back_weight A (adjugate_weight hl.reflect hx z)
  have hd : A.delta (-z) = A.reflected.delta z := by simpa using (A.reflected_delta (-z)).symm
  have he := complementary_Q ha hl hy (-z)
  rw [neg_neg,← A.reversed_P, P_adjugate,map_smul,map_smul,map_smul,
    hd] at he
  exact smul_right_injective _ hz.delta_ne he

end Order
end Upq.Angular
