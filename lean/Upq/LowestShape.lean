import Upq.Schur
import Upq.FirstShapes
import Upq.FirstContribution

/-! # The unique constituent in the generating degree -/

noncomputable section
open ClassicalFPP Finset
namespace Upq

theorem part_abs {x y : ℝ} (hu : max x 0 ≤ max y 0) (hd : min y 0 ≤ min x 0) :
    |x| ≤ |y| ∧ (|x| = |y| → x = y) := by
  simp only [abs_eq_max_neg, max_def, min_def] at *
  split_ifs at * <;> constructor <;> intros <;> linarith

namespace Datum
variable (D : Datum)
variable {S : Finset (Index D.p D.q)} {a b : ℤ}

theorem lowest_shape_only (hc : D.Cut S) (hsep : Separates D.τ.val S a b)
    {μ : D.Weight} (ho : D.G.Occurs D.X μ)
    (hm : 0 < (Shape.ofWeight a b D.τ).multiplicity D.G a b μ) : μ = D.τ := by
  have hi := (Shape.ofWeight a b D.τ).inside_of_mult D.G a b hm
  let x := fun i ↦ entry μ.val i - entry (vacuum D.p D.q a b) i
  let y := fun i ↦ entry D.τ.val i - entry (vacuum D.p D.q a b) i
  have he (i) : |x i| ≤ |y i| ∧ (|x i| = |y i| → x i = y i) := by
    have hu := hi.1 i
    have hd := hi.2 i
    rw [Shape.ofWeight_pos, Shape.ofWeight_pos] at hu
    rw [Shape.ofWeight_neg, Shape.ofWeight_neg] at hd
    exact part_abs hu hd
  have hle : ∀ i ∈ univ, |x i| ≤ |y i| := fun i _ ↦ (he i).1
  have hsum := le_antisymm (sum_le_sum hle) (D.least_degree hc hsep μ ho)
  apply Subtype.ext
  apply entry_injective
  funext i
  exact sub_left_inj.mp ((he i).2 ((sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ _)))

theorem shape_first_positive (hc : D.Cut S) (hsep : Separates D.τ.val S a b)
    (ht : D.G.FirstTests D.X D.H D.τ) {Q : Shape D.p D.q}
    (hq : Q ∈ (Shape.ofWeight a b D.τ).neighbors)
    (μ : D.Weight) (ho : D.G.Occurs D.X μ) (hm : 0 < Q.multiplicity D.G a b μ) :
    D.G.PositiveAt D.X D.H μ := by
  obtain ⟨r,s,hr,hs,hη⟩ := hq
  exact D.contribution_positive hc hsep ht hr hs hη μ ho
    (Q.inside_of_mult D.G a b hm).contained

end Datum
end Upq
