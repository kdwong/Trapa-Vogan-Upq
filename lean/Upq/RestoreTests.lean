import Upq.RecoveredForm
import Upq.DeletionTests
import Upq.FirstEquivalence

/-! # Lemma 11.3. The first tests on the remaining angular list -/

namespace Upq.Angular.Opposition

theorem restore_tests {mixed} : (signs mixed).RestoreTests := by
  intro D R b t hd hr _ hc hu ht hg he
  apply tests_iff.mpr
  intro n A ha δ hδ L hl
  have hb := atMost_add.mpr (show AtMost b D ∧ AtMost b R from
    ⟨fun x hx ↦ (hd x hx).le,fun x hx ↦ (hr x hx).le⟩)
  exact Order.recovered_form ha hl.rational hb
    (Order.compressed_block hr hc ht hg hd hu ha hδ hl) (he A ha δ hδ L hl)

end Upq.Angular.Opposition
