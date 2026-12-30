import Upq.Aq.Exterior
import Upq.Aq.CompactStrings

/-! # Compact middle degrees and changes of Levi subgroup -/

namespace Upq.Aq

def degree : Columns → ℕ
  | [] => 0
  | c :: J => degree J + (c.r * upper J + c.s * lower J)

variable {A B C J : Columns} {p q m n : ℕ}

@[simp] theorem upper_cons (c : Column) (J : Columns) :
    upper (c :: J) = c.r + upper J := by simp [upper]
@[simp] theorem lower_cons (c : Column) (J : Columns) :
    lower (c :: J) = c.s + lower J := by simp [lower]
@[simp] theorem upper_nil : upper [] = 0 := rfl
@[simp] theorem lower_nil : lower [] = 0 := rfl

theorem degree_append (A B : Columns) : degree (A ++ B) = degree A + degree B +
    (upper A * upper B + lower A * lower B) := by
  induction A with
  | nil => simp [degree]
  | cons c A ih =>
    rw [List.cons_append,degree,ih,degree,upper_cons,lower_cons,upper_append,lower_append]
    ring

@[simp] theorem degree_shift (a : ℤ) (J : Columns) : degree (shift a J) = degree J := by
  induction J with
  | nil => rfl
  | cons c J ih =>
    change degree (c.shift a :: shift a J) = _
    rw [degree,degree,ih,upper_shift,lower_shift]
    rfl

theorem degree_refine (c : Column) (h : Signature B c.r c.s) (A C : Columns) :
    degree (A ++ B ++ C) = degree (A ++ [c] ++ C) + degree B := by
  simp only [degree_append,upper_append,lower_append,h.1,h.2,degree,upper_cons,
    lower_cons,upper_nil,lower_nil]
  ring

theorem Signature.rank_eq {J : Columns} (h : Signature J p q) : rank J = p+q := by
  rw [Aq.rank_eq,h.1,h.2]

theorem Signature.shift {J : Columns} (h : Signature J p q) (k : ℤ) :
    Signature (Aq.shift k J) p q := by
  simpa only [Signature,upper_shift,lower_shift] using h

theorem shift_twice (a b : ℤ) (J : Columns) : shift a (shift b J) = shift (a+b) J := by
  rw [shift,shift,shift,List.map_map]
  exact List.map_congr_left fun c _ ↦ by
    cases c
    simp [Column.shift]
    omega

@[simp] theorem shift_zero (J : Columns) : shift 0 J = J := by
  have h : Column.shift 0 = id := by funext c; cases c; simp [Column.shift]
  simp [shift,h]

/-- Within a consecutive segment of blocks the restored coordinates
differ by the rank of the suffix. The inducing exponents coincide. -/
theorem restored_segment {d : ℕ} {J B : Columns} (hr : rank C = d)
    (he : J = shift (-(d : ℤ)) B) (A : Columns) (i : ℕ) (hi : i < B.length) :
    ∃ (j : Fin (A ++ B ++ C).length) (k : Fin J.length),
      j.val = A.length + i ∧ k.val = i ∧ exponent (A ++ B ++ C) j = exponent J k := by
  subst J d
  obtain ⟨j,hj,h⟩ := exponent_middle A B C i hi
  exact ⟨j,⟨i,by simpa [shift] using hi⟩,hj,rfl,h⟩

end Upq.Aq
