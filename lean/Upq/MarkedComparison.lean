import Upq.MarkedFactors
import Upq.LoweringSign

/-! # The two-column comparison on compact auxiliary spaces -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Sides
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {A : Order n} {x : Row} {D R : Rows}
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    {i : Fin a} {k : Fin b} {L : Space a} {N : Space b}

theorem crossing_sign (h : Opposition.LowerCut A x D R) (hc : A.CutAt x.γ S.mark)
    (hd : Antitone (S.old A i k)) (hl : L.Simple ((S.L A).γ - box i))
    (hn : N.Simple ((S.R A).γ - box k)) 
    {Φ : Double (S.Z A L N) →ₗ[ℂ] U} {F : Module.End ℂ U}
    (hg : ColumnForm (E := S.Z A L N) A x (S.parts A L N)
      (S.factors A hl.rational hn.rational x.γ) (S.productForm A hl.rational hn.rational) Φ F)
    (z : S.Z A L N) : 0 ≤ (⟪F (Φ (direct z)),Φ (direct z)⟫_ℂ).re := by
  obtain ⟨ht,hb⟩ := h.right_signs hc hd hn
  exact form_sign (V := (S.L A).coeff L) (W := (S.R A).coeff N) (Φ := Φ) (F := F)
    h hc k ((S.L A).side_blocks hl.rational _) ((S.R A).side_blocks hn.rational _)
    (h.left_signs hc hd hl) ht hb hg z

end Upq.Angular.Sides
