import Upq.LoweringWeights
import Upq.CompactKAction

/-! # The image of the second column -/

noncomputable section
open LinearMap Finset
open scoped TensorProduct InnerProductSpace
namespace Upq.Angular.JointFace
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M c)

theorem A_pure (hl : L.Rational) (hn : N.Rational)
    (p : (S.L A).coeff L) (q : (S.R A).coeff N) :
    (S.factors A hl hn c).A (p ⊗ₜ[ℂ] q) =
      (S.L A).weightCasimir hl (-c) p ⊗ₜ[ℂ] q :=
  onLeft_apply ((S.L A).weightCasimir hl (-c)) p q

theorem B_pure (hl : L.Rational) (hn : N.Rational)
    (p : (S.L A).coeff L) (q : (S.R A).coeff N) :
    (S.factors A hl hn c).B (p ⊗ₜ[ℂ] q) =
      p ⊗ₜ[ℂ] (S.R A).weightCasimir hn c q :=
  onRight_apply ((S.R A).weightCasimir hn c) p q

theorem Φ_second (hl : L.Rational) (hn : N.Rational)
    (p : (S.L A).coeff L) (q : (S.R A).coeff N) :
    F.Φ A ((S.factors A hl hn c).second (p ⊗ₜ[ℂ] q)) =
      F.twoL (L.K (-c) p.val) q.val + F.twoR p.val (N.K c q.val) := by
  rw [Φ_apply,first_second,last_second,A_pure,B_pure,lowerL_pure,lowerR_pure]
  rfl

/-- The cancellation of the two cross raisings in the second column. -/
theorem cross_second (hm : M.Rational) (hl : L.Rational) (hn : N.Rational)
    (i k) (z : S.Z A L N) :
    M.E (S.l i) (S.r k) (F.Φ A ((S.factors A hl hn c).second z)) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv,add_zero]
  | tmul p q => rw [Φ_second,map_add,cross_twoL _ hm,cross_twoR _ hm,neg_add_cancel]

theorem Φ_one_left (p : (S.L A).coeff L) (q : (S.R A).coeff N) (i) :
    F.lowerL A ((S.L A).coord L i p ⊗ₜ[ℂ] q) =
      M.E S.mark (S.l i) (F.oneR (L.component i p.val) q.val) := by
  rw [lowerL_pure,Order.coord_val,twoL_single]

theorem Φ_one_right (p : (S.L A).coeff L) (q : (S.R A).coeff N) (k) :
    F.lowerR A (p ⊗ₜ[ℂ] (S.R A).coord N k q) =
      M.E (S.r k) S.mark (F.oneL p.val (N.component k q.val)) := by
  rw [lowerR_pure,Order.coord_val,twoR_single]

end Upq.Angular.JointFace
