import Upq.Angular
import Upq.ExchangeScalar

/-! # The compact opposition operator

Labels are kept in angular order. The permutation σ lists these labels
in inducing order. To change the sign of the first radius, move it past
the later labels, change its sign at the last position and move it back.
Repeat this for the remaining positions. On the upper invariants the
sign change has scalar one. -/

noncomputable section
namespace Upq.Angular

def Row.radius (x : Row) : ℝ := (x.diameter : ℝ) / 2

structure Order (n : ℕ) where
  row : Fin n → Row
  σ : Equiv.Perm (Fin n)

variable {n : ℕ}
namespace Order
variable (A : Order n)

def γ : Weight n := fun i ↦ (A.row i).γ
def ν (i : Fin n) : ℝ := (A.row i).radius

def rows : Rows := Finset.univ.val.map A.row

/-- The positions in A.row are in decreasing angular order. -/
def Presents (D : Rows) : Prop :=
  A.rows = D ∧ Antitone A.γ ∧ Antitone (A.ν ∘ A.σ)

theorem card (D : Rows) (h : A.Presents D) : D.card = n := by
  rw [← h.1]
  simp [rows]

theorem nonnegative (i : Fin n) : 0 ≤ A.ν i := by
  unfold ν Row.radius Row.diameter
  exact div_nonneg (by exact_mod_cast (sub_nonneg.mpr (A.row i).valid)) (by norm_num)

def after (i : Fin n) := (List.finRange n).filter (fun j ↦ decide (i < j))

/-- The labels in a crossing and the argument of the rank-one operator. -/
structure Crossing (n : ℕ) where
  i : Fin n
  j : Fin n
  x : ℝ

def outward (i j : Fin n) : Crossing n :=
  ⟨A.σ i,A.σ j,A.ν (A.σ i) - A.ν (A.σ j)⟩

def inward (i j : Fin n) : Crossing n :=
  ⟨A.σ i,A.σ j,A.ν (A.σ i) + A.ν (A.σ j)⟩

def sweep (i : Fin n) :=
  (after i).map (A.outward i) ++ (after i).reverse.map (A.inward i)

def word := (List.finRange n).flatMap A.sweep

theorem regular {D : Rows} (h : A.Presents D) (c : Crossing n) (hc : c ∈ A.word) :
    c.i ≠ c.j ∧ 0 ≤ c.x := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hi with hi|hi
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have hij := of_decide_eq_true (List.mem_filter.mp hj).2
    exact ⟨A.σ.injective.ne hij.ne, sub_nonneg.mpr (h.2.2 hij.le)⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have hij := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hj)).2
    exact ⟨A.σ.injective.ne hij.ne,add_nonneg (A.nonnegative _) (A.nonnegative _)⟩

def operator (L : Space n) : List (Crossing n) → Module.End ℂ L.V
  | [] => 1
  | c :: cs => operator L cs * L.exchange A.γ c.i c.j c.x

def H (L : Space n) := A.operator L A.word

theorem operator_append (L : Space n) (a b : List (Crossing n)) :
    A.operator L (a++b) = A.operator L b * A.operator L a := by
  induction a with
  | nil => simp [operator]
  | cons x xs ih => simp only [List.cons_append,operator,ih,mul_assoc]

end Order
end Upq.Angular
