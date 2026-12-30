import Upq.TraceTheorem

/-! # Separation of the two marked matrices in a product of traces -/

noncomputable section
namespace Upq.Kernel

variable {p q n m : ℕ} {f g : Mat p q → ℂ}

structure Closed (n : ℕ) (f : Mat p q → ℂ) : Prop where
  homogeneous : Homogeneous n f
  fixed : FixedPolynomial f

theorem Closed.const (c : ℂ) : Closed 0 (fun _ : Mat p q ↦ c) :=
  ⟨.constant c, fun _ _ _ _ ↦ hasDerivAt_const _ c⟩

theorem Closed.mul (hf : Closed n f) (hg : Closed m g) :
    Closed (n+m) (fun X ↦ f X * g X) := by
  refine ⟨hf.homogeneous.mul hg.homogeneous, ?_⟩
  intro a b hab X
  simpa using (hf.fixed a b hab X).fun_mul (hg.fixed a b hab X)

theorem Word.closed {A : Mat p q → Mat p q} (h : Word n A) :
    Closed n (fun X ↦ Matrix.trace (A X)) := ⟨h.homogeneous, h.fixed⟩

/-- If Y and Z are in the same cycle, they cut it into two words.
Otherwise each matrix lies in a separate cycle. -/
inductive Normal {p q : ℕ} : ℕ → ℕ → ℕ → Triple p q ℂ → Prop
  | scalar {d f} : Closed d f → Normal d 0 0 (fun X _ _ ↦ f X)
  | y {d i f A} : Closed d f → Word i A →
      Normal (d+i) 1 0 (fun X Y _ ↦ f X * Matrix.trace (Y * A X))
  | z {d i f A} : Closed d f → Word i A →
      Normal (d+i) 0 1 (fun X _ Z ↦ f X * Matrix.trace (Z * A X))
  | joined {d i j f A B} : Closed d f → Word i A → Word j B →
      Normal (d+i+j) 1 1 (fun X Y Z ↦ f X * Matrix.trace (Y * (A X * Z * B X)))
  | apart {d i j f A B} : Closed d f → Word i A → Word j B →
      Normal (d+i+j) 1 1 (fun X Y Z ↦
        f X * Matrix.trace (Y * A X) * Matrix.trace (Z * B X))

variable {i j k l : ℕ} {F G : Triple p q ℂ}

theorem Normal.mul (hf : Normal n i j F) (hg : Normal m k l G)
    (hy : i+k ≤ 1) (hz : j+l ≤ 1) :
    Normal (n+m) (i+k) (j+l) (fun X Y Z ↦ F X Y Z * G X Y Z) := by
  cases hf <;> cases hg <;> try omega
  case scalar.scalar hf _ hg =>
    exact .scalar (hf.mul hg)
  case scalar.y hf _ _ _ _ hg ha =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.y (hf.mul hg) ha
  case scalar.z hf _ _ _ _ hg ha =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.z (hf.mul hg) ha
  case scalar.joined hf _ _ _ _ _ _ hg ha hb =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.joined (hf.mul hg) ha hb
  case scalar.apart hf _ _ _ _ _ _ hg ha hb =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.apart (hf.mul hg) ha hb
  case y.scalar hf ha _ hg =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.y (hf.mul hg) ha
  case y.z hf ha _ _ _ _ hg hb =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.apart (hf.mul hg) ha hb
  case z.scalar hf ha _ hg =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.z (hf.mul hg) ha
  case z.y hf ha _ _ _ _ hg hb =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.apart (hf.mul hg) hb ha
  case joined.scalar hf ha hb _ hg =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.joined (hf.mul hg) ha hb
  case apart.scalar hf ha hb _ hg =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm,
      mul_left_comm] using Normal.apart (hf.mul hg) ha hb

end Upq.Kernel
