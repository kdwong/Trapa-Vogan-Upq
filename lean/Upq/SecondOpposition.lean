import Upq.SecondFace
import Upq.DirectLoweringSign

/-! # Opposition on the second column and the sign on the first -/

noncomputable section
open LinearMap Finset
open scoped TensorProduct InnerProductSpace
namespace Upq.Angular.JointFace
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M x.γ)

theorem second_opposition (ha : Antitone A.γ) (hm : M.Rational) (hl : L.Rational)
    (hn : N.Rational) (z : S.Z A L N) :
    A.H (M.omitAt S.mark) (F.Φ A ((S.factors A hl hn x.γ).second z)) =
      F.Φ A ((S.factors A hl hn x.γ).second (S.productForm A hl hn z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul p q =>
    rw [second_pure,Sides.productForm,TensorProduct.map_tmul,second_pure]
    exact (F.second_face hm hl hn A).opposition (hm.omitAt S.mark) hl.defining hn.defining
      ha p.property q.property

theorem lower_nonnegative {D R : Rows} {i : Fin a} {k : Fin b}
    (h : Opposition.LowerCut A x D R) (hc : A.CutAt x.γ S.mark)
    (hb : (A.adjoinAt x S.mark m).Presents (x ::ₘ (D+R))) (hd : Antitone (S.old A i k))
    (hl : L.Simple ((S.L A).γ - box i)) (hn : N.Simple ((S.R A).γ - box k))
    (hm : M.Simple (S.raised A x m i k)) (z : S.Z A L N) :
    0 ≤ (⟪A.H (M.omitAt S.mark) (F.Φ A (direct z)),F.Φ A (direct z)⟫_ℂ).re := by
  apply F.direct_positive h hc hb hd hl hn hm _ z
  intro y hy
  rw [F.second_opposition h.present.2.1 hm.rational,hy,map_zero,map_zero]

end Upq.Angular.JointFace
