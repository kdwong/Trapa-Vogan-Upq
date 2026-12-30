import Upq.MarkedCasimir
import Upq.ReturnedForm

/-! # The sign of each direct lowering when the second column respects the radical -/

noncomputable section
open LinearMap Finset
open scoped TensorProduct InnerProductSpace
namespace Upq.Angular.JointFace
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M x.γ)

theorem marked_action (hc : A.CutAt x.γ S.mark) (hm : M.Rational)
    (hl : L.Rational) (hn : N.Rational) (m : Fin (n+1)) (j) (z : Double (S.Z A L N)) :
    M.casimir (A.adjoinAt x S.mark m).γ S.mark (S.mark.succAbove j) (F.Φ A z) =
    F.Φ A (S.parts A L N j ((S.factors A hl hn x.γ).K z)) := by
  rcases S.cases j with ⟨i,rfl⟩|⟨k,rfl⟩
  · have e : (A.adjoinAt x S.mark m).γ S.mark ≤
        (A.adjoinAt x S.mark m).γ (S.mark.succAbove (S.left i)) := by
      rw [Order.γ,Order.γ,Order.adjoin_new,Order.adjoin_old]
      exact Sides.left_angle hc i
    rw [hm.casimir_of_ge e (F.Φ_weight hm m z)]
    exact F.casimir_left hm hl hn i z
  · have e : (A.adjoinAt x S.mark m).γ (S.mark.succAbove (S.right k)) ≤
        (A.adjoinAt x S.mark m).γ S.mark := by
      rw [Order.γ,Order.γ,Order.adjoin_new,Order.adjoin_old]
      exact (Sides.right_angle hc k).le
    rw [hm.casimir_of_le e,Module.End.mul_apply]
    exact F.casimir_right hm hl hn k z

theorem direct_positive {D R : Rows} {i : Fin a} {k : Fin b}
    (h : Opposition.LowerCut A x D R) (hc : A.CutAt x.γ S.mark)
    (hb : (A.adjoinAt x S.mark m).Presents (x ::ₘ (D+R))) (hd : Antitone (S.old A i k))
    (hl : L.Simple ((S.L A).γ - box i)) (hn : N.Simple ((S.R A).γ - box k))
    (hm : M.Simple (S.raised A x m i k))
    (he : ∀ z, S.productForm A hl.rational hn.rational z = 0 →
      A.H (M.omitAt S.mark) (F.Φ A ((S.factors A hl.rational hn.rational x.γ).second z)) = 0)
    (z : S.Z A L N) :
    0 ≤ (⟪A.H (M.omitAt S.mark) (F.Φ A (direct z)),F.Φ A (direct z)⟫_ℂ).re := by
  have hp := h.full _ hb _ (Sides.first hc hd m) M hm
  exact Sides.crossing_sign (Φ := F.Φ A) (F := A.H (M.omitAt S.mark)) h hc hd hl hn
    (Order.returned_form (E := S.Z A L N) (p := S.factors A hl.rational hn.rational x.γ)
      (Φ := F.Φ A) h.present hb hm.rational hp (lt_of_lt_of_le zero_lt_one (h.radius hc k))
      h.regular (Sides.factor_blocks hc hl.rational hn.rational) (F.Φ_weight hm.rational m)
      (F.marked_action hc hm.rational hl.rational hn.rational m) he) z

end Upq.Angular.JointFace
