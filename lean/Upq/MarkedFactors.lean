import Upq.SeparatedSigns
import Upq.MixedSign

/-! # The required comparison on the two auxiliary weight spaces -/

noncomputable section
open LinearMap
open scoped TensorProduct
namespace Upq.Angular.Sides
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {A : Order n} {x : Row} {D R : Rows}
    {i : Fin a} {k : Fin b} {L : Space a} {N : Space b}
section
variable (S A L N)
abbrev Z := (S.L A).coeff L ⊗[ℂ] (S.R A).coeff N
def parts : Fin n → Module.End ℂ (Double (S.Z A L N)) :=
  S.both ((S.L A).coord L) ((S.R A).coord N)
end

def factors (S : Sides n a b) (A : Order n) (hl : L.Rational) (hn : N.Rational) (c : ℤ) :
    Interlacing (Module.End ℂ (S.Z A L N)) :=
  S.mixed A ((S.L A).coord L) ((S.R A).coord N)
    ((S.L A).side hl (-c)) ((S.R A).side hn c)

def productForm (S : Sides n a b) (A : Order n) (hl : L.Rational) (hn : N.Rational) :
    Module.End ℂ (S.Z A L N) :=
  TensorProduct.map ((S.L A).restricted hl.defining) ((S.R A).restricted hn.defining)

theorem factor_blocks (hc : A.CutAt x.γ S.mark) (hl : L.Rational) (hn : N.Rational) :
    A.RadialBlocks (S.parts A L N) (S.factors A hl hn x.γ).upper (S.factors A hl hn x.γ).lower
      (S.factors A hl hn x.γ).K A.ν (A.distance x.γ) :=
  mixed_blocks hc ((S.L A).side_blocks hl _) ((S.R A).side_blocks hn _)

theorem factor_onto (h : Opposition.LowerCut A x D R) (hc : A.CutAt x.γ S.mark)
    (hd : Antitone (S.old A i k)) (hl : L.Simple ((S.L A).γ - box i))
    (hn : N.Simple ((S.R A).γ - box k)) :
    Function.Surjective (S.factors A hl.rational hn.rational x.γ).S := by
  obtain ⟨_,hb⟩ := h.right_signs hc hd hn
  exact Side.total_onto (h.left_signs hc hd hl)
    (S.orderProj A ((S.L A).coord L) ((S.R A).coord N)) hb

end Upq.Angular.Sides
