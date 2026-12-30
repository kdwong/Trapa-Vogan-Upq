import Upq.FaceWeights
import Upq.ExtremalVectors
import Upq.FacePolynomial
import Upq.DualSigns

/-! # Section 5.5 and the auxiliary restriction in Section 11 -/

namespace Upq.Angular.Opposition
open Multiset
variable {n : ℕ} {A : Order n} {D R : Rows} {δ : Weight n} {L : Space n}

/-- Extend the test one row at a time, starting with the largest remaining
angular weight. The weak inequalities on the two weights persist through ties. -/
theorem face_induction (ha : A.Presents D) (hl : L.Simple δ)
    (hb : ∀ y ∈ R, ∀ i, y.γ ≤ A.γ i ∧ y.γ ≤ δ i) :
    (tests (D+R) → First A.γ δ → A.Nonnegative L) ∧
    (∀ a : ℤ, auxiliary (D+R) a → Subtract A.γ δ → A.PolyNonnegative L a) := by
  induction R using Multiset.strongInductionOn generalizing n D with
  | _ R ih =>
    by_cases hz : R = 0
    · rw [hz,add_zero]
      exact ⟨fun t hδ ↦ t A ha δ hδ L hl,fun _ t hδ ↦ t A ha δ hδ L hl⟩
    obtain ⟨x,hx,hm⟩ := first_row hz
    have hg := fun i ↦ (hb x hx i).1
    have hd := fun i ↦ (hb x hx i).2
    obtain ⟨k,hk⟩ := A.append_sorted x ha hg
    obtain ⟨M,hs,⟨F⟩⟩ := hl.extend hd
    obtain ⟨K,rfl⟩ := exists_cons_of_mem hx
    have hr : ∀ y ∈ K, ∀ i, y.γ ≤ (A.append x k).γ i ∧ y.γ ≤ extendWeight δ x.γ i := by
      intro y hy i
      rw [Order.append_γ]
      induction i using Fin.lastCases with
      | last =>
        rw [extend_last,extend_last]
        exact ⟨hm y (mem_cons_of_mem hy),hm y (mem_cons_of_mem hy)⟩
      | cast i =>
        rw [extend_old,extend_old]
        exact hb y (mem_cons_of_mem hy) i
    obtain ⟨ht,hp⟩ := ih K (lt_cons_self _ _) hk hs hr
    rw [add_cons,← cons_add]
    constructor
    · intro h hδ
      apply Order.face_positive F hl.rational hs.rational hk hg
      exact ht h (by rw [Order.append_γ]; exact hδ.extend hd)
    · intro a h hδ
      apply Order.face_poly F hl.rational hs.rational hk hg
      exact hp a h (by rw [Order.append_γ]; exact hδ.extend hd)

theorem tests_left (hc : Cut D R) (h : tests (D+R)) : tests D :=
  fun _ ha _ hδ _ hl ↦ (face_induction ha hl (hc.extend_bound ha hδ.bound)).1 h hδ

theorem faces {mixed} : (signs mixed).Faces := by
  intro D R hc h
  refine ⟨tests_left hc h,tests_from_dual (tests_left hc.dual ?_)⟩
  have ht : tests (dual (D+R)) := (dual_tests (D+R)).mpr h
  rwa [dual_add,add_comm] at ht

theorem auxiliary_face {mixed} : (signs mixed).AuxiliaryFace := by
  intro D R a hc h n A ha δ hδ L hl
  exact (face_induction ha hl (hc.extend_bound ha hδ.bound)).2 a h hδ

end Upq.Angular.Opposition
