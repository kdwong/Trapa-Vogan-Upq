import Upq.ExchangeDiagonal
import Upq.ExchangeCommon

/-! # Transformation of the parabolic character -/

noncomputable section
open Finset Module
namespace Upq.Angular
namespace Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ι : Type} [DecidableEq ι]

namespace Frame
variable {S : Frame ι} {U : ι → ι → End ℂ V} {f : V →ₗ[ℂ] ℂ} {r : ℝ}

variable {l m : ι → ℤ} {δ ε : ι → ℂ}

/-- The two opposite changes of order, with all other positions fixed. -/
structure Swap (S : Frame ι) (l m : ι → ℤ) : Prop where
  ab : l S.a + 1 = l S.b
  dc : l S.d + 1 = l S.c
  separated : l S.a ≠ l S.d
  a : m S.a = l S.b
  b : m S.b = l S.a
  c : m S.c = l S.d
  d : m S.d = l S.c
  unique : ∀ i j, m i = m j → (m i ≠ l i ∨ m j ≠ l j) → i = j
  rest : ∀ i, i ≠ S.a → i ≠ S.b → i ≠ S.c → i ≠ S.d → m i = l i

namespace Swap
variable (s : S.Swap l m)
include s
omit [DecidableEq ι] in
theorem positions (i : ι) : m i = l i ∨ i = S.a ∨ i = S.b ∨ i = S.c ∨ i = S.d := by
  by_contra! h
  exact h.1 (s.rest i h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

omit [DecidableEq ι] in
theorem bounds (i : ι) : l i - 1 ≤ m i ∧ m i ≤ l i + 1 := by
  obtain ⟨ha,hb,_,h₁,h₂,h₃,h₄,_⟩ := id s
  rcases s.positions i with h|rfl|rfl|rfl|rfl <;> omega

omit [DecidableEq ι] in
theorem before {i j : ι} (h : Common (l+m) i j) : i ≠ j ∧ l i ≤ l j := by
  have := s.bounds i
  have := s.bounds j
  simp only [Common,Pi.add_apply] at h
  exact ⟨by rintro rfl; simp at h,by omega⟩

omit [DecidableEq ι] in
theorem after {i j : ι} (hn : i ≠ j) (h : m i ≤ m j) :
    Common (l+m) i j ∨ (i = S.b ∧ j = S.a) ∨ (i = S.c ∧ j = S.d) := by
  obtain ⟨ha,hb,hs,h₁,h₂,h₃,h₄,_⟩ := id s
  have := s.bounds i
  have := s.bounds j
  have h' : m i = m j → m i = l i ∧ m j = l j := by
    intro e
    by_contra! hne
    exact hn (s.unique i j e (or_iff_not_imp_left.mpr fun h₀ ↦ hne (not_not.mp h₀)))
  simp only [Common,Pi.add_apply]
  by_cases he : l i + m i = l j + m j ∧ (l i + m i) % 2 = 1
  · rcases s.positions i with hi|rfl|rfl|rfl|rfl <;>
      rcases s.positions j with hj|rfl|rfl|rfl|rfl <;> first | contradiction | omega | simp
  left
  exact (show l i + m i < l j + m j ∨ l i + m i = l j + m j ∧
    (l i + m i) % 2 = 0 by omega).imp_right fun h ↦ ⟨h.1,h.2,hn⟩

theorem shift (i : ι) : (m i : ℂ) - l i = root S.a S.b i - root S.c S.d i := by
  have ha := congrArg (Int.cast (R := ℂ)) s.ab
  have hb := congrArg (Int.cast (R := ℂ)) s.dc
  push_cast at ha hb
  by_cases h : i = S.a
  · subst i; simp [root,S.ab,S.ac,S.ad,s.a,← ha]
  by_cases k : i = S.b
  · subst i; simp [root,S.ab.symm,S.bc,S.bd,s.b,← ha]
  by_cases g : i = S.c
  · subst i; simp [root,S.ac.symm,S.bc.symm,S.cd,s.c,← hb]
  by_cases u : i = S.d
  · subst i; simp [root,S.ad.symm,S.bd.symm,S.cd.symm,s.d,← hb]
  simp [root,h,k,g,u,s.rest i h k g u]

end Swap

structure Character (l : ι → ℤ) (δ : ι → ℂ) (U : ι → ι → End ℂ V) (f : V →ₗ[ℂ] ℂ) : Prop where
  diagonal : ∀ i v, f (U i i v) = δ i * f v
  off : ∀ i j, i ≠ j → l i ≤ l j → ∀ v, f (U i j v) = 0

theorem Highest.exchange (h : S.Highest U f r) (s : S.Swap l m)
    (hc : Character l δ U f) (he : ∀ i, ε i = δ i - ((m i:ℂ) - l i)) :
    Character m ε U (h.pair.series 0) := by
  constructor
  · intro i v
    rw [h.diagonal (hc.diagonal i),he,s.shift]
    ring
  intro i j hn hle v
  rcases s.after hn hle with hj | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hk : Kills (l+m) U f := fun a b ha ↦ hc.off a b (s.before ha).1 (s.before ha).2
    obtain ⟨ha,hb,_,h₁,h₂,h₃,h₄,_⟩ := id s
    apply h.common _ _ _ _ hk i j hj v <;> simp only [Pi.add_apply] <;> omega
  · exact h.pair.first v
  have := h.pair.second v
  simpa only [Highest.pair,up,LinearMap.add_apply,add_sub_cancel_left] using this

end Frame
end Transposition
end Upq.Angular
end
