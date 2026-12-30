import Upq.Aq.Restoration
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! # Restriction of nilradical weights to the block center

We retain the integral weight on each central circle. A matrix unit
of the nilradical contributes +1 in an earlier column and -1 in a later
column. The argument applies to every monomial in any tensor power. -/

namespace Upq.Aq

abbrev Row := List ℤ

def inducing : Columns → ℕ → Row
  | [], _ => []
  | c :: J, d => (c.size : ℤ) * (c.low - (rank J + d)) :: inducing J d

def totals : Columns → Row → Row → Row
  | [], _, _ => []
  | c :: J, u, v => ((u.take c.r).sum + (v.take c.s).sum) ::
      totals J (u.drop c.r) (v.drop c.s)

def evaluate : Row → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | a :: w, f => a * f 0 + evaluate w (fun k ↦ f (k+1))

def Raised (a b : Row) : Prop :=
  ∃ R : Multiset (ℕ × ℕ), (∀ e ∈ R, e.1 < e.2) ∧ ∀ f : ℕ → ℤ,
    evaluate b f = evaluate a f + (R.map fun e ↦ f e.1 - f e.2).sum

theorem Raised.le {a b : Row} (h : Raised a b) {f : ℕ → ℤ} (ha : Antitone f) :
    evaluate a f ≤ evaluate b f := by
  obtain ⟨R,hr,he⟩ := h
  rw [he]
  apply le_add_of_nonneg_right
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨e,he,rfl⟩ := Multiset.mem_map.mp hx
  exact sub_nonneg.mpr (ha (hr e he).le)

def left (k i : ℕ) : ℤ := if i < k then 1 else 0
def right (k i : ℕ) : ℤ := if i < k then 0 else -1

theorem antitone_left (k : ℕ) : Antitone (left k) := by
  intro i j h
  unfold left
  split_ifs <;> omega

theorem antitone_right (k : ℕ) : Antitone (right k) := by
  intro i j h
  unfold right
  split_ifs <;> omega

theorem eval_left (w : Row) (n : ℕ) : evaluate w (left n) = (w.take n).sum := by
  induction w generalizing n with
  | nil => simp [evaluate]
  | cons a w ih =>
    cases n with
    | zero =>
      have h : (fun k ↦ left 0 (k+1)) = left 0 := by ext; simp [left]
      rw [evaluate,h,ih]
      simp [left]
    | succ n =>
      have h : (fun k ↦ left (n+1) (k+1)) = left n := by ext; simp [left]
      rw [evaluate,h,ih]
      simp [left]

theorem eval_right (w : Row) (n : ℕ) : evaluate w (right n) = -(w.drop n).sum := by
  induction w generalizing n with
  | nil => simp [evaluate]
  | cons a w ih =>
    cases n with
    | zero =>
      have h : (fun k ↦ right 0 (k+1)) = right 0 := by ext; simp [right]
      rw [evaluate,h,ih]
      simp [right,add_comm]
    | succ n =>
      have h : (fun k ↦ right (n+1) (k+1)) = right n := by ext; simp [right]
      rw [evaluate,h,ih]
      simp [right]

theorem charges (A B : Columns) :
    ((inducing (A ++ B) 0).take A.length).sum = charge A (rank B) ∧
      ((inducing (A ++ B) 0).drop A.length).sum = charge B 0 := by
  have aux (J : Columns) : (inducing J 0).sum = charge J 0 := by
    induction J <;> simp_all [inducing,charge]
  induction A with
  | nil => simp [charge,aux]
  | cons c A ih =>
    simp only [List.cons_append,List.length_cons,inducing,List.take_succ_cons,
      List.sum_cons,List.drop_succ_cons,rank_append,Int.natCast_add,charge,ih.1,ih.2]
    simp

theorem block_traces (A B : Columns) (u v : Row) :
    ((totals (A ++ B) u v).take A.length).sum =
      (u.take (upper A)).sum + (v.take (lower A)).sum ∧
    ((totals (A ++ B) u v).drop A.length).sum =
      ((u.drop (upper A)).take (upper B)).sum + ((v.drop (lower A)).take (lower B)).sum := by
  induction A generalizing u v with
  | nil =>
    have ht (J : Columns) (x y : Row) :
        (totals J x y).sum = (x.take (upper J)).sum + (y.take (lower J)).sum := by
      induction J generalizing x y with
      | nil => simp [totals,upper,lower]
      | cons c J ih =>
        rw [totals,List.sum_cons,ih]
        simp only [upper,lower,List.map_cons,List.sum_cons]
        rw [List.take_add,List.take_add,List.sum_append,List.sum_append]
        exact add_add_add_comm _ _ _ _
    simp [ht,upper,lower]
  | cons c A ih =>
    specialize ih (u.drop c.r) (v.drop c.s)
    rw [List.cons_append,totals,List.length_cons,List.take_succ_cons,List.sum_cons,
      List.drop_succ_cons,ih.1,ih.2,List.drop_drop,List.drop_drop]
    simp only [upper,lower,List.map_cons,List.sum_cons]
    rw [List.take_add,List.take_add,List.sum_append,List.sum_append]
    exact ⟨add_add_add_comm _ _ _ _,trivial⟩

end Upq.Aq
