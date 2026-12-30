import Upq.Requests

/-! # Equations (51), (77) and the multiplicities in (107) -/

namespace Upq.Angular
open Multiset

/-- For a row of angle b and upper endpoint u the radius is u−b/2.
A positive radius needs two equal rows to supply both endpoints,
whereas radius zero needs one. -/
def capacity (D : Rows) (b u : ℤ) : ℕ :=
  if b = 2*u then D.count (slot b u) else D.count (slot b u) / 2

def PairedCounts (D : Rows) (b : ℤ) : Prop :=
  ∀ u, b ≤ 2*u → capacity D b (u+1) ≤ capacity D b u

/-- The comparison starts at the radius b/2−a. -/
structure TailCounts (D : Rows) (b a : ℤ) : Prop where
  step : ∀ u, b-a ≤ u → D.count (slot b (u+1)) ≤ D.count (slot b u)
  parity : D.count (slot b (b-a)) = D.count (slot b (b-a+1)) →
    2 ∣ D.count (slot b (b-a))

variable {D : Rows} {b a u v : ℤ}

theorem PairedCounts.mono (h : PairedCounts D b) (hu : b ≤ 2*u) (hv : u ≤ v) :
    capacity D b v ≤ capacity D b u := by
  induction v, hv using Int.leInduction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k (by omega)).trans ih

theorem TailCounts.mono (h : TailCounts D b a) (hu : b-a ≤ u) (hv : u ≤ v) :
    D.count (slot b v) ≤ D.count (slot b u) := by
  induction v, hv using Int.leInduction with
  | base => exact le_rfl
  | succ k hk ih => exact (h.step k (hu.trans hk)).trans ih

/-- The two inequalities in (107). -/
theorem TailCounts.double (h : TailCounts D b a)
    (hr : ∃ x ∈ D, x.γ = b ∧ b-a < x.u) :
    1 ≤ D.count (slot b (b-a+1)) ∧ 2 ≤ D.count (slot b (b-a)) := by
  obtain ⟨x,hx,hb,hu⟩ := hr
  have hm := h.mono (u := b-a+1) (v := x.u) (by omega) (by omega)
  rw [slot_of_γ hb] at hm
  have hpos := count_pos.mpr hx
  have hs := h.step (b-a) le_rfl
  refine ⟨by omega,?_⟩
  by_cases he : D.count (slot b (b-a)) = D.count (slot b (b-a+1))
  · have := h.parity he
    omega
  · omega

/-- A distinct row for every endpoint from a to b−a+1. -/
theorem available (h : TailCounts D b a) (hp : PairedCounts D b) (ha : 2*a < b)
    (hr : ∃ x ∈ D, x.γ = b ∧ b-a < x.u) :
    portion b a (b-2*a+2).toNat ≤ D := by
  obtain ⟨h₁,h₂⟩ := h.double hr
  have hc : 1 ≤ capacity D b (b-a) := by unfold capacity; split <;> omega
  apply Multiset.le_iff_count.mpr
  intro x
  by_cases hx : x ∈ portion b a (b-2*a+2).toNat
  · have hγ := portion_uniform b a _ x hx
    obtain ⟨hu,hcount⟩ := count_portion_le (a := a) (b-2*a+2).toNat (by omega) hx
    have he : slot b x.u = x := slot_of_γ hγ
    have hv := x.valid
    unfold Row.γ at hγ
    by_cases htop : x.u = b-a+1
    · rw [← htop,he] at h₁
      split at hcount <;> omega
    · have hlow := hc.trans (hp.mono (u := x.u) (by omega) (by omega))
      unfold capacity at hlow
      rw [he] at hlow
      split at hlow <;> split at hcount <;> omega
  · rw [count_eq_zero_of_notMem hx]
    exact Nat.zero_le _

end Upq.Angular
