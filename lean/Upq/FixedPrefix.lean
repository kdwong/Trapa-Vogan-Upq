import Upq.FirstInsert
import Upq.RestrictFaces
import Upq.WeightPreimage

/-! # Extending a first test across unchanged initial coordinates -/

noncomputable section
open Multiset
namespace Upq.Angular
variable {n : ℕ} {D R : Rows} {A : Order n} {L : Space n}

theorem Order.fixed_first {δ : Weight n} {x : Row} {k : Fin (n+1)} {M : Space (n+1)}
    (ha : A.Presents D) (hs : (A.prepend x k).Presents (x ::ₘ D)) (hb : AtMost x.γ D)
    (hl : L.Simple δ) (hm : M.Simple (frontWeight δ x.γ)) (hp : A.Nonnegative L) :
    (A.prepend x k).Nonnegative M := by
  obtain ⟨F⟩ := hl.headFace hm
  intro v hv
  rw [Order.prepend_γ] at hv
  obtain ⟨p,hp',rfl⟩ := F.head_preimage hl hm hv
  rw [A.head_H x k F.toHeadMap hl.rational hm.rational hs
    (fun i ↦ hb _ (ha.1 ▸ A.mem_rows i)) p hp',F.isometry]
  exact hp _ hp'

namespace Opposition

theorem fixed_prefix (hc : Cut D R) (ht : tests R) (ha : A.Presents (D+R))
    {i j : Fin n} (hij : i < j) (hi : ∀ y ∈ D, A.γ i < y.γ)
    (hl : L.Simple (A.γ + box i - box j)) : A.Nonnegative L := by
  induction D using Multiset.strongInductionOn generalizing n with
  | _ D ih =>
    by_cases he : D = 0
    · rw [he,zero_add] at ha
      exact ht A ha _ ⟨hl.dominant,i,j,hij,rfl⟩ L hl
    obtain ⟨x,hx,hmax⟩ := first_row he
    have hi' := hi x hx
    have hr := hc x hx
    obtain ⟨U,rfl⟩ := exists_cons_of_mem hx
    rw [cons_add] at ha
    have hb : AtMost x.γ (U+R) :=
      atMost_add.mpr ⟨fun y hy ↦ hmax y (mem_cons_of_mem hy),fun y hy ↦ (hr y hy).le⟩
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      obtain ⟨B,a,k,hb',rfl⟩ := Order.mark ha
      obtain ⟨hs,_,hrel⟩ := Order.marked_first hb' hb ha
      apply hrel.nonnegative hl.rational
      have hw : (B.adjoinAt x a k).γ = frontWeight B.γ x.γ :=
        (Order.same_γ ha hs).trans (B.prepend_γ x k)
      rw [hw] at hl hi' hi
      induction i using Fin.cases with
      | zero => rw [front_zero] at hi'; exact (lt_irrefl _ hi').elim
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j =>
          have hδ : frontWeight B.γ x.γ + box i.succ - box j.succ =
              frontWeight (B.γ + box i - box j) x.γ := by
            funext l
            induction l using Fin.cases <;> simp [box,(Fin.succ_ne_zero _).symm]
          rw [hδ] at hl
          have hd : Antitone (B.γ + box i - box j) := by
            intro u v huv
            simpa only [front_old] using hl.dominant (Fin.succ_le_succ_iff.mpr huv)
          obtain ⟨N,hn⟩ := Space.External.simple hd
          apply Order.fixed_first hb' hs hb hn hl
          refine ih U (lt_cons_self _ _) (fun y hy ↦ hc y (mem_cons_of_mem hy)) hb'
            (Fin.succ_lt_succ_iff.mp hij) ?_ hn
          exact fun y hy ↦ by simpa using hi y (mem_cons_of_mem hy)

end Opposition
end Upq.Angular
