import Upq.MoveEnds
import Upq.HeadFace

/-! # Moving the largest endpoint beyond a prescribed compact type -/

namespace Upq.Angular
open Finset Multiset
variable {n : ℕ} {D : Rows} {A : Order n} {L : Space n} {δ : Weight n}

theorem distant_head (x : Row) (ha : A.Presents D) (hl : L.Simple δ) :
    ∃ (z : Row) (k : Fin (n+1)) (M : Space (n+1)), Enlargement x z D ∧
      (A.prepend z k).Presents (z ::ₘ D) ∧ M.Simple (frontWeight δ z.γ) ∧
      Nonempty (L.HeadFace M z.γ) := by
  let d := ∑ i, (δ i).natAbs
  obtain ⟨z,hz,hd⟩ := enlarge x D ((d:ℤ)-x.v)
  have hγ : ∀ i, A.γ i ≤ z.γ := fun i ↦
    hz.leading.atMost _ (ha.1 ▸ A.mem_rows i)
  have hb : ∀ i, δ i ≤ z.γ := by
    intro i
    have hi : (δ i).natAbs ≤ d :=
      Finset.single_le_sum (f := fun j ↦ (δ j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have := hz.fixed
    unfold Row.γ
    omega
  obtain ⟨M,hm,hF⟩ := hl.extendHead hb
  obtain ⟨k,hk⟩ := A.prepend_sorted z ha hγ
  exact ⟨z,k,M,hz,hk,hm,hF⟩

end Upq.Angular
