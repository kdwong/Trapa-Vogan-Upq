import Upq.ExtremeMove
import Upq.DistantHead
import Upq.OrthogonalTypes
import Upq.HeadFace
import Upq.HeadProduct

/-! # Deletion in Lemma 9.1 -/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace Upq.Angular
open Multiset
variable {D : Rows} {x y : Row} {a b : ℤ}
namespace Opposition
variable {mixed : Rows → ℤ → ℤ → ℕ → Prop}

theorem delete_extreme : (signs mixed).DeleteExtreme := by
  intro x D he hp n A ha U hu
  apply Order.nonnegative_of_simple hu
  intro L δ hl
  obtain ⟨z,k,M,hz,hk,hm,⟨F⟩⟩ := distant_head x ha hl
  have hγ : ∀ i, A.γ i ≤ z.γ := fun i ↦ hz.leading.atMost _ (ha.1 ▸ A.mem_rows i)
  have hp' : positive (z ::ₘ D) := (extreme_iff he hz.fixed hz.bigger.le).mp hp
  intro v hv
  have hv' := F.weight hv
  rw [← A.prepend_γ z k] at hv'
  have h := hp' _ hk _ hm.rational _ hv'
  rw [A.head_H z k F.toHeadMap hl.rational hm.rational hk hγ _ hv,F.isometry] at h
  exact h

end Opposition
end Upq.Angular
