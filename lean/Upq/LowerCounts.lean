import Upq.ReflectedParity
import Upq.RestrictFaces
import Upq.EqualCounts

/-! # Lemma 12.4. The radii in the leading angular block -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Opposition
variable {b a s : ℤ} (ht : tests D) (h : Uniform b D) (he : auxiliary D a)
include ht h he

theorem uniform_step (hu : 2*a < b) {u : ℤ} (hu' : b-a ≤ u) :
    D.count (slot b (u+1)) ≤ D.count (slot b u) := by
  obtain ⟨A,ha⟩ := presentation D
  have hz : (a:ℝ) < ((u+1:ℤ):ℝ) := by exact_mod_cast (show a < u+1 by omega)
  have hc : (b:ℝ)+1 ≤ ((u+1:ℤ):ℝ) + a := by exact_mod_cast (show b+1 ≤ u+1+a by omega)
  have hr := reflected_regular ht ha h.atMost he hz hc
  have hf := (regular_cut_iff ht ha h.atMost (s := u+1) (by omega)).mp hr
    D 0 (add_zero _).symm (by simp [Cut])
  rwa [add_sub_cancel_right,h.occurs_eq (show b < 2*(u+1) by omega),
    h.occurs_eq (show b < 2*u by omega)] at hf

theorem uniform_tail (hu : 2*a < b) : TailCounts D b a := by
  refine ⟨fun _ ↦ uniform_step ht h he hu,?_⟩
  intro heq
  by_cases hd : D = 0
  · simp [hd]
  obtain ⟨A,ha⟩ := presentation D
  obtain ⟨j,hj,_⟩ := Order.last_block ha hd
  have hc : occurrences D (b-a+1) = occurrences D (b-a+1-1) := by
    rw [add_sub_cancel_right,h.occurs_eq (show b < 2*(b-a+1) by omega),
      h.occurs_eq (show b < 2*(b-a) by omega),heq]
  have hp := reflected_parity ht h he ha hj (by omega) (by omega) hc
  rw [h.occurs_eq (show b < 2*(b-a+1) by omega),← heq] at hp
  exact even_iff_two_dvd.mp hp

omit ht h he in
theorem lower_counts {mixed} : (signs mixed).LowerCounts := by
  intro D b a hb ht he ha
  obtain ⟨M,R,rfl,hm,hr⟩ := first_block hb
  have hc := hm.cut hr
  have hs := uniform_tail (tests_left hc ht) hm (auxiliary_face (mixed := mixed) hc he) ha
  have hh (u) : (M+R).count (slot b u) = M.count (slot b u) := by
    have hn : slot b u ∉ R := fun hu ↦ (hr _ hu).ne (slot_γ _ _)
    rw [Multiset.count_add,Multiset.count_eq_zero_of_notMem hn,add_zero]
  constructor
  · intro u hu
    rw [hh,hh]
    exact hs.step u hu
  · rw [hh,hh]
    exact hs.parity

end Opposition
end Upq.Angular
