import Upq.CompressedHead

/-! # The compressed limits after any number of equal leading entries -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
open Filter Topology Hermitian
variable {δ : Weight n} {b t : ℤ} {s : ℝ}
open Multiset
variable {R : Rows}

theorem compressed_block (hr : Below b R) (hc : b+1 < 2*t)
    (ht : Opposition.tests R) (hg : Opposition.regularAbove R t)
    (hd : Uniform b D) (hu : ∀ x ∈ D, x.u < t) (ha : A.Presents (D+R))
    (he : Subtract A.γ δ) (hl : L.Simple δ) : A.CompressedLimit L b t := by
  induction n generalizing D with
  | zero => obtain ⟨j,_⟩ := he.2; exact Fin.elim0 j
  | succ n ih =>
    by_cases h₀ : D = 0
    · rw [h₀,zero_add] at ha
      exact compressed_base ha he hl ht (fun y hy ↦ (hr y hy).le) hc hg
    obtain ⟨A,x,k,rfl⟩ := split_head A
    have hx : x ∈ D+R := by
      rw [← ha.1,prepend_rows]
      exact mem_cons_self _ _
    have hxd : x ∈ D := by
      rcases mem_add.mp hx with h|h
      · exact h
      obtain ⟨y,hy⟩ := exists_mem_of_ne_zero h₀
      have hy' : y ∈ (A.prepend x k).rows := ha.1.symm ▸ mem_add.mpr (.inl hy)
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy'
      have hi := ha.2.1 (Fin.zero_le i)
      change ((A.prepend x k).row i).γ ≤ ((A.prepend x k).row 0).γ at hi
      rw [prepend_zero,hd _ hy] at hi
      exact False.elim ((hr x h).not_ge hi)
    have hxb := hd x hxd
    obtain ⟨E,heq⟩ := exists_cons_of_mem hxd
    rw [← hxb]
    apply compressed_adjoin ha (hu x hxd) he hl
    intro δ' he' L' hl'
    rw [hxb]
    rw [heq,cons_add] at ha
    exact ih (D := E) (fun y hy ↦ hd y (heq.symm ▸ mem_cons_of_mem hy))
      (fun y hy ↦ hu y (heq.symm ▸ mem_cons_of_mem hy)) (presents_tail ha) he' hl'

end Order
end Upq.Angular
