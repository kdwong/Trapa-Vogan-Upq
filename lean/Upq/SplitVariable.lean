import Upq.Separate
import Upq.Lines

/-! # The two integral displacements on opposite sides of a position -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}

namespace Order

def displace (w : List (Fin n)) (p q : ℕ) (i : Fin n) : ℤ := if i ∈ w then p else q

theorem split_divide {V : Type} [AddCommGroup V] [Module ℂ V]
    {w : List (Fin n)} {i : Fin n} {N : ℕ} {r : ℂ} {f : ℕ → ℕ → V}
    (hp : i ∈ w → r ≠ 0) (hq : i ∉ w → ∀ q : ℕ, N ≤ q → r - q ≠ 0)
    (h : Separate N (fun p q ↦ (r - displace w p q i) • f p q)) : Separate N f := by
  by_cases hi : i ∈ w
  · apply Separate.divide_first ((Scalar.const r).sub Scalar.param) (by simpa using hp hi)
    simpa [displace,hi] using h
  · apply Separate.divide_second (hq hi)
    simpa [displace,hi] using h

theorem insert_mem {i : Fin n} {x : L.V} (hx : x ∈ L.weight (η-box i)) :
    L.insertAt i x ∈ L.defining.weight η := by
  apply (L.defining_weight _ _).mpr
  intro j
  rw [L.insert_apply]
  split
  · subst j; exact hx
  · exact Submodule.zero_mem _

theorem insert_term (hl : L.Rational) {i : Fin n} {x : L.V}
    (hx : x ∈ L.weight (η-box i)) (j : Fin n) :
    L.E i j x ∈ L.weight (η-box j) := by
  simpa only [L.insert_apply,if_true] using term_weight hl j i (insert_mem hx)

theorem down_column (A : Order n) (L : Space n) (u : Weight n) (z : ℝ) (i : Fin n) (x : L.V) :
    ((z:ℂ)-u i) • L.insertAt i x = A.down L u z (L.insertAt i x) +
      ∑ j, if A.earlier i j then L.insertAt j (L.E i j x) else 0 := by
  apply L.bundle_ext
  intro j
  rw [map_smul,map_add,down_apply,map_sum]
  simp only [L.insert_apply,apply_ite (L.component j),apply_ite (L.E _ _),map_zero]
  rw [sum_eq_single i,sum_eq_single j]
  · by_cases hi : i = j
    · subst j; simp
    · simp [hi]
  · intro k _ hk; simp [hk]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

end Order
end Upq.Angular
