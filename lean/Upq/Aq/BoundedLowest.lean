import Upq.Aq.BalancedContents
import Upq.Aq.LargeFlag

/-! # The unique lowest type in the bounded upper-trivial case -/

noncomputable section
open ClassicalFPP
namespace Upq

theorem Blocks.Equality.of_centered {p q h : ℕ} {d : UnitaryBlockDatum p q}
    {μ : UnitaryWeight p q} (e : Equality d μ) (hs : (Aq.Blocks.unordered d).Centered h) :
    μ = d.lowestWeight := by
  have ht (i : Fin p) : μ.top i = d.lowestWeight.top i := by
    simpa [offset,Aq.Blocks.orientation_zero hs] using e.topChoice i
  have hb (i : Fin q) : μ.bottom i = d.lowestWeight.bottom i := by
    simpa [offset,Aq.Blocks.orientation_zero hs] using e.bottomChoice i
  exact congrArg₂ UnitaryWeight.mk (funext ht) (funext hb)

namespace Datum
open Blocks
variable (D : Datum)

private theorem bottom_bound (hz : D.InRange) (j : Fin D.q) :
    |D.τ.val.bottom j| ≤ ((D.p-D.q : ℕ) : ℝ) := by
  rw [Nat.cast_sub hz.2.1]
  exact hz.2.2 j

set_option maxHeartbeats 480000 in
/-- The compact support theorem allows any lowest type as input.
The bound excludes parallelograms, so no orientation can be reversed. -/
theorem lowest_unique (hz : D.InRange) (μ : D.Weight) (hm : D.G.Lowest D.X μ) :
    D.τ = μ := by
  obtain ⟨d, hd, ho, hp⟩ := D.block_support
  have he := (transfer_to_specified D d hd ho hp).1
  have hm' := equality_of_lowest d hd μ (hp μ hm.1)
    (D.G.total_eq D.X (μ := μ) (τ := base d hd) D.integral hm.1 ho) (hm.2 (base d hd) ho)
  have hs := Aq.Blocks.centered_of_lowest hd (Nat.add_sub_of_le hz.2.1).symm he
    (D.G.total_eq D.X (μ := D.τ) (τ := base d hd) D.integral D.lowest.1 ho) hz.1 (D.bottom_bound hz)
  exact Subtype.ext ((he.of_centered hs).trans (hm'.of_centered hs).symm)

theorem centered_labels (hz : D.InRange) {B : Aq.Blocks} (hb : B.Labels D.G D.X) :
    B.Centered (D.p-D.q) := by
  obtain ⟨_,d,hd,rfl,⟨μ,hμ,hx⟩,_⟩ := hb
  have he : D.τ.val = d.lowestWeight := (congrArg Subtype.val (D.lowest_unique hz μ hx)).trans hμ
  have heq := equality_of_lowest d hd D.τ (by rw [he]; exact fun _ ↦ le_rfl)
    (by rw [he]) (by rw [he])
  exact Aq.Blocks.centered_of_lowest hd (Nat.add_sub_of_le hz.2.1).symm heq
    (by rw [he]) hz.1 (D.bottom_bound hz)

end Datum
end Upq
