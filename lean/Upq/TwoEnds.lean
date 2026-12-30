import Upq.CounterRadius

/-! # A distinct extremal row at each end of the list

A large radius on the remainder supplies a lower endpoint no larger
than the one deleted. This also deals with the case of a single angular
block. The sufficiency assertion of Lemma 9.4 is unnecessary here. -/

namespace Upq.Angular
open Multiset

variable {x y : Row} {D : Rows}

theorem lower_row (h : D ≠ 0) :
    ∃ y R, D = y ::ₘ R ∧ Extreme y.dual (dual R) := by
  obtain ⟨z,R,hr,he⟩ := extreme_row (D := dual D) (by simpa [← card_pos] using h)
  refine ⟨z.dual,dual R,?_,by simpa using he⟩
  simpa using congrArg dual hr

theorem lower_smallest (h : Extreme y.dual (dual D)) (hx : x ∈ y ::ₘ D) : y.v ≤ x.v := by
  rcases mem_cons.mp hx with rfl|hx
  · exact le_rfl
  · simpa [Row.dual] using h.1 _ (dual_mem.mpr hx)

namespace SignPredicates
variable {S : SignPredicates} {m : ℕ}

structure TwoEnds (S : SignPredicates) (m : ℕ) (x y : Row) (D : Rows) : Prop where
  size : D.card+2 = m
  middle : D ≠ 0
  fails : S.Fails (x ::ₘ y ::ₘ D)
  upper : Extreme x (y ::ₘ D)
  lower : Extreme y.dual (x.dual ::ₘ dual D)

theorem two_ends (zero : S.Vacuous) (tests : S.PositiveTests)
    (faces : S.Faces) (equal : S.EqualCounts) (lower : S.LowerCounts)
    (top : S.RemoveCounter m) (large : S.LargeRadius m)
    (size : D.card = m) (fail : S.Fails D) : ∃ x y R, S.TwoEnds m x y R := by
  have hne : D ≠ 0 := fun h ↦ fail.2 (h.symm ▸ zero.1)
  obtain ⟨x,L,rfl,he⟩ := extreme_row hne
  obtain ⟨hb,hp,ha,hn⟩ := top size fail he
  have hl : L ≠ 0 := fun h ↦ hn (h.symm ▸ zero.2 _)
  obtain ⟨z,hz,hγ⟩ := first_row hl
  rw [card_cons] at size
  obtain ⟨hg,hr⟩ := large size hp ha hn hz hγ
  have hcard := enough_rows faces equal lower (tests hp) ha hγ hg hr
  obtain ⟨w,hw,hwγ,hwu⟩ := hr
  obtain ⟨y,R,rfl,hy⟩ := lower_row hl
  rw [card_cons] at size hcard
  have hv : y.v ≤ x.v := by
    have := lower_smallest hy hw
    unfold Row.γ at hwγ hwu
    omega
  refine ⟨x,y,R,⟨by omega,card_pos.mp (by omega),fail,he,?_⟩⟩
  exact hy.cons (by simpa [Row.dual] using hv)
    (by simpa using hb _ (mem_cons_self _ _))

theorem Fails.dualize (h : S.Fails D) (dp : S.DualPositive) (dt : S.DualTests) :
    S.Fails (dual D) := ⟨(dt _).mpr h.1,fun hp ↦ h.2 ((dp _).mp hp)⟩

theorem TwoEnds.reflect (h : S.TwoEnds m x y D) (dp : S.DualPositive) (dt : S.DualTests) :
    S.TwoEnds m y.dual x.dual (dual D) := by
  refine ⟨by simpa using h.size,by simpa [← card_pos] using h.middle,?_,h.lower,?_⟩
  · rw [cons_swap]
    simpa using h.fails.dualize dp dt
  · simpa using h.upper

theorem TwoEnds.orient (h : S.TwoEnds m x y D) (dp : S.DualPositive) (dt : S.DualTests) :
    ∃ x y D z, S.TwoEnds m x y D ∧ z ∈ D ∧ x.v + y.u ≤ z.γ := by
  obtain ⟨z,hz⟩ := exists_mem_of_ne_zero h.middle
  by_cases he : x.v + y.u ≤ z.γ
  · exact ⟨x,y,D,z,h,hz,he⟩
  · refine ⟨_,_,_,z.dual,h.reflect dp dt,dual_mem.mpr hz,?_⟩
    rw [Row.dual_γ]
    change -y.u + -x.v ≤ -z.γ
    omega

end SignPredicates
end Upq.Angular
