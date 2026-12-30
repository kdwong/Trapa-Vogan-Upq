import Upq.IntervalProduct
import Upq.SecondLowering

/-! # The second column lies on the highest face of the old representation -/

noncomputable section
open LinearMap Finset
open scoped TensorProduct InnerProductSpace
namespace Upq.Angular.JointFace
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M x.γ)

def secondMap : L.Bundle →ₗ[ℂ] N.Bundle →ₗ[ℂ] M.V :=
  F.twoL.compl₁₂ (L.K (-x.γ)) LinearMap.id + F.twoR.compl₁₂ LinearMap.id (N.K x.γ)

theorem second_apply (p : L.Bundle) (q : N.Bundle) :
    F.secondMap p q = F.twoL (L.K (-x.γ) p) q + F.twoR p (N.K x.γ q) := rfl

theorem second_pure (hl : L.Rational) (hn : N.Rational)
    (p : (S.L A).coeff L) (q : (S.R A).coeff N) :
    F.Φ A ((S.factors A hl hn x.γ).second (p ⊗ₜ[ℂ] q)) = F.secondMap p.val q.val :=
  F.Φ_second hl hn p q

theorem second_face (hm : M.Rational) (hl : L.Rational) (hn : N.Rational) (A : Order n) :
    IntervalMap S A L.defining N.defining (M.omitAt S.mark) F.secondMap := by
  constructor
  · intro i j p q
    have h₁ : M.E (S.l i) (S.l j) (F.twoL (L.K (-x.γ) p) q) =
        -F.twoL (L.defining.E j i (L.K (-x.γ) p)) q :=
      neg_eq_iff_eq_neg.mp (F.twoL_left hm q (j,i) _).symm
    have h₂ : M.E (S.l i) (S.l j) (F.twoR p (N.K x.γ q)) =
        -F.twoR (L.defining.E j i p) (N.K x.γ q) :=
      neg_eq_iff_eq_neg.mp (F.twoR_left hm (N.K x.γ q) (j,i) _).symm
    change M.E (S.l i) (S.l j) (F.secondMap p q) = _
    rw [second_apply,map_add,h₁,h₂,Space.K_equivariant hl,second_apply,neg_add]
  · intro k l p q
    have h₁ : M.E (S.r k) (S.r l) (F.twoL (L.K (-x.γ) p) q) =
        F.twoL (L.K (-x.γ) p) (N.defining.E k l q) :=
      (F.twoL_right hm _ (k,l) _).symm
    have h₂ : M.E (S.r k) (S.r l) (F.twoR p (N.K x.γ q)) =
        F.twoR p (N.defining.E k l (N.K x.γ q)) :=
      (F.twoR_right hm _ (k,l) _).symm
    change M.E (S.r k) (S.r l) (F.secondMap p q) = _
    rw [second_apply,map_add,h₁,h₂,Space.K_equivariant hn,second_apply]
  · intro p hp q hq
    rw [← F.second_pure hl hn (A := A) ⟨p,hp⟩ ⟨q,hq⟩]
    exact F.old_weight hm _
  · intro p hp q hq i k
    rw [← F.second_pure hl hn (A := A) ⟨p,hp⟩ ⟨q,hq⟩]
    exact F.cross_second hm hl hn i k _

end Upq.Angular.JointFace
