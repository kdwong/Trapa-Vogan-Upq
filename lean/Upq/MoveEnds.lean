import Upq.TwoEnds

/-! # Section 13.1, variation of the two extreme endpoints -/

namespace Upq.Angular
open Multiset

variable {D : Rows} {x y z : Row}

structure Enlargement (x z : Row) (D : Rows) : Prop where
  fixed : z.v = x.v
  bigger : x.u < z.u
  leading : Strict z D
  radial : ∀ w ∈ D, w.diameter < z.diameter

theorem enlarge (x : Row) (D : Rows) (k : ℤ) :
    ∃ z, Enlargement x z D ∧ k < z.u := by
  have hne : x ::ₘ D ≠ 0 := cons_ne_zero
  obtain ⟨w,_,hw⟩ := exists_max_image Row.diameter hne
  let m := max k (x.v+w.diameter)
  obtain ⟨z,hv,hz⟩ := strict_exists (pair m m ::ₘ x ::ₘ D) x.v
  have hu : m < z.u := by simpa [pair] using hz.2 _ (mem_cons_self _ _)
  have hx : x.u < z.u := hz.2 _ (mem_cons_of_mem (mem_cons_self _ _))
  refine ⟨z,⟨hv,hx,hz.mono ((le_cons_self _ _).trans (le_cons_self _ _)),?_⟩,
    (le_max_left _ _).trans_lt hu⟩
  intro v hy
  apply (hw _ (mem_cons_of_mem hy)).trans_lt
  change _ < z.u-z.v
  have := (le_max_right _ _).trans_lt hu
  omega

theorem Enlargement.opposite (h : Enlargement x z (y ::ₘ D))
    (he : Extreme y.dual (x.dual ::ₘ dual D)) :
    Extreme y.dual (z.dual ::ₘ dual D) := by
  have hm : x.dual ∈ x.dual ::ₘ dual D := mem_cons_self _ _
  have hu : z.dual.u = x.dual.u := by simp [Row.dual,h.fixed]
  have hb : z.dual.γ ≤ x.dual.γ := by
    rw [Row.dual_γ,Row.dual_γ]
    have := h.fixed
    have := h.bigger
    unfold Row.γ
    omega
  refine ⟨?_,?_⟩
  · intro w hw
    rcases mem_cons.mp hw with rfl|hw
    · exact hu.trans_le (he.1 _ hm)
    · exact he.1 _ (mem_cons_of_mem hw)
  · intro w hw heq
    rcases mem_cons.mp hw with rfl|hw
    · exact hb.trans (he.2 _ hm (hu.symm.trans heq))
    · exact he.2 _ (mem_cons_of_mem hw) heq

namespace SignPredicates
variable (S : SignPredicates)

/-- The implication of Lemma 9.1 needed to retain a negative square. -/
def Move : Prop :=
  ∀ {x z D}, Extreme x D → Enlargement x z D → S.Positive (z ::ₘ D) → S.Positive (x ::ₘ D)

variable {S : SignPredicates} {m : ℕ}

theorem Fails.enlarge (hf : S.Fails (x ::ₘ D)) (top : S.RemoveCounter m)
    (first : S.FirstInsert) (move : S.Move) (size : (x ::ₘ D).card = m)
    (he : Extreme x D) (hz : Enlargement x z D) : S.Fails (z ::ₘ D) := by
  obtain ⟨_,hp,ha,_⟩ := top size hf he
  exact ⟨(first hz.leading.extreme hz.leading.atMost hp).mpr (by rw [hz.fixed]; exact ha),
    fun h ↦ hf.2 (move he hz h)⟩

/-- The last row is taken sufficiently far out to come first in
radial order relative to the middle list. -/
structure Distant (S : SignPredicates) (m : ℕ) (x y : Row) (D : Rows) : Prop where
  size : D.card + 2 = m
  middle : D ≠ 0
  fails : S.Fails (x ::ₘ y ::ₘ D)
  upper : Strict x (y ::ₘ D)
  lower : Strict y.dual (dual D)
  radial : ∀ w ∈ D, w.diameter < y.diameter
  left : y.v < x.v+1

theorem TwoEnds.extend (h : S.TwoEnds m x y D) (dp : S.DualPositive) (dt : S.DualTests)
    (top : S.RemoveCounter m) (first : S.FirstInsert) (move : S.Move) :
    ∃ X Y, S.Distant m X Y D ∧ X.v = x.v ∧ Y.u = y.u := by
  obtain ⟨X,hx,_⟩ := enlarge x (y ::ₘ D) 0
  obtain ⟨Z,hz,hn⟩ := enlarge y.dual (X.dual ::ₘ dual D) (-X.v)
  have hv : Z.dual.u = y.u := by simp [Row.dual,hz.fixed]
  have hf := h.fails.enlarge top first move (by simpa using h.size) h.upper hx
  have hf' : S.Fails (y.dual ::ₘ X.dual ::ₘ dual D) := by
    rw [cons_swap]
    simpa using hf.dualize dp dt
  have hf'' := hf'.enlarge top first move (by simpa using h.size) (hx.opposite h.lower) hz
  refine ⟨X,Z.dual,⟨h.size,h.middle,?_,?_,?_,?_,?_⟩,hx.fixed,hv⟩
  · rw [cons_swap]
    simpa using hf''.dualize dp dt
  · constructor
    · intro w hw
      rcases mem_cons.mp hw with rfl|hw
      · have := hz.leading.1 _ (mem_cons_self _ _)
        rw [Row.dual_γ] at this ⊢
        omega
      · exact hx.leading.1 _ (mem_cons_of_mem hw)
    · intro w hw
      rcases mem_cons.mp hw with rfl|hw
      · rw [hv]
        exact hx.leading.2 _ (mem_cons_self _ _)
      · exact hx.leading.2 _ (mem_cons_of_mem hw)
  · rw [Row.dual_dual]
    exact hz.leading.mono (le_cons_self _ _)
  · intro w hw
    have := hz.radial w.dual (mem_cons_of_mem (dual_mem.mpr hw))
    simp only [Row.diameter,Row.dual] at this ⊢
    omega
  · change -Z.u < X.v+1
    omega

end SignPredicates
end Upq.Angular
