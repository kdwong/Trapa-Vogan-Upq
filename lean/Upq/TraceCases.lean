import Upq.TraceProducts

/-! # Cyclically ordering the marked factors inside a trace -/

noncomputable section
namespace Upq.Kernel

variable {p q n i j : ℕ}

theorem Path.normal {A : Triple p q (Mat p q)} (h : Path n i j A)
    (hy : i ≤ 1) (hz : j ≤ 1) :
    Normal n i j (fun X Y Z ↦ Matrix.trace (A X Y Z)) := by
  cases h with
  | plain h => exact .scalar h.closed
  | @y a b i j A B ha hb =>
    cases hb with
    | @plain b B hb =>
      have he : (fun X Y Z : Mat p q ↦ Matrix.trace (A X * Y * B X)) =
          (fun X Y Z ↦ Matrix.trace (Y * (B X * A X))) := by
        funext X Y Z
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [he]
      simpa only [Nat.zero_add, Nat.add_zero, Nat.add_comm, one_mul] using
        Normal.y (Closed.const 1) (hb.mul ha)
    | y => omega
    | @z b c _ _ B C hb hc =>
      cases hc with
      | @plain c C hc =>
        have he : (fun X Y Z ↦ Matrix.trace (A X * Y * (B X * Z * C X))) =
            (fun X Y Z ↦ Matrix.trace (Y * (B X * Z * (C X * A X)))) := by
          funext X Y Z
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
        rw [he]
        simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, one_mul]
          using Normal.joined (Closed.const 1) hb (hc.mul ha)
      | y | z => omega
  | @z a b i j A B ha hb =>
    cases hb with
    | @plain b B hb =>
      have he : (fun X Y Z : Mat p q ↦ Matrix.trace (A X * Z * B X)) =
          (fun X Y Z ↦ Matrix.trace (Z * (B X * A X))) := by
        funext X Y Z
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [he]
      simpa only [Nat.zero_add, Nat.add_zero, Nat.add_comm, one_mul] using
        Normal.z (Closed.const 1) (hb.mul ha)
    | z => omega
    | @y b c _ _ B C hb hc =>
      cases hc with
      | @plain c C hc =>
        have he : (fun X Y Z ↦ Matrix.trace (A X * Z * (B X * Y * C X))) =
            (fun X Y Z ↦ Matrix.trace (Y * ((C X * A X) * Z * B X))) := by
          funext X Y Z
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
        rw [he]
        simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, one_mul]
          using Normal.joined (Closed.const 1) (hc.mul ha) hb
      | y | z => omega

theorem Traces.normal {F : Triple p q ℂ} (h : Traces n i j F) (hy : i ≤ 1) (hz : j ≤ 1) :
    Normal n i j F := by
  induction h with
  | constant c => exact .scalar (Closed.const c)
  | mul ha _ ih => exact (ha.normal (by omega) (by omega)).mul (ih (by omega) (by omega)) hy hz

end Upq.Kernel
