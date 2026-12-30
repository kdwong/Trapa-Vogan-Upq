import Upq.Word
import Upq.GradedSpan

/-! # The trace theorem for the two diagonal general linear groups

Use the quiver with two vertices and one arrow for each of the four
blocks of each of X,Y,Z. A path is written by separating successive
occurrences of Y or Z by words in X and J. Both vertex projections are
linear combinations of I and J. The three degrees count X,Y,Z respectively. -/

noncomputable section
namespace Upq.Kernel

abbrev Triple (p q : ℕ) (V : Type) := Mat p q → Mat p q → Mat p q → V

inductive Path {p q : ℕ} : ℕ → ℕ → ℕ → Triple p q (Mat p q) → Prop
  | plain {n A} : Word n A → Path n 0 0 (fun X _ _ ↦ A X)
  | y {n m i j A F} : Word n A → Path m i j F →
      Path (n+m) (i+1) j (fun X Y Z ↦ A X * Y * F X Y Z)
  | z {n m i j A F} : Word n A → Path m i j F →
      Path (n+m) i (j+1) (fun X Y Z ↦ A X * Z * F X Y Z)

inductive Traces {p q : ℕ} : ℕ → ℕ → ℕ → Triple p q ℂ → Prop
  | constant (c : ℂ) : Traces 0 0 0 (fun _ _ _ ↦ c)
  | mul {n m i j k l A F} : Path n i j A → Traces m k l F →
      Traces (n+m) (i+k) (j+l) (fun X Y Z ↦ Matrix.trace (A X Y Z) * F X Y Z)

open Finset TensorPair Upq.Compact
variable {p q : ℕ}

/-- Infinitesimal invariance under simultaneous changes of basis. -/
def Simultaneous (F : Triple p q ℂ) : Prop :=
  ∀ a b : Index p q, sign a = sign b → ∀ X Y Z,
    HasDerivAt (fun t : ℂ ↦ F (X + t • direction a b X)
      (Y + t • direction a b Y) (Z + t • direction a b Z)) 0 0

private def pairWith (Y : Mat p q) (B : Index p q → Index p q → ℂ) :=
  ∑ i, ∑ j, Y i j * B i j

private theorem pair_deriv (a b : Index p q) (Y : Mat p q)
    (B : ℂ → Index p q → Index p q → ℂ) (C : Index p q → Index p q → ℂ)
    (h : ∀ i j, HasDerivAt (fun t ↦ B t i j)
      (C i j - (if j = a then B 0 i b else 0) + (if i = b then B 0 a j else 0)) 0) :
    HasDerivAt (fun t : ℂ ↦ pairWith (Y + t • direction a b Y) (B t)) (pairWith Y C) 0 := by
  let D i j := C i j - (if j = a then B 0 i b else 0) + (if i = b then B 0 a j else 0)
  have he : (∑ i, ∑ j, (direction a b Y i j * B 0 i j + Y i j * D i j)) = pairWith Y C := by
    simp only [D, pairWith, direction_entry, sub_mul, mul_add, mul_sub, ite_mul, mul_ite,
      zero_mul, mul_zero, sum_add_distrib, sum_sub_distrib, sum_ite_irrel]
    simp
  rw [← he]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hy : HasDerivAt (fun t : ℂ ↦ (Y + t • direction a b Y) i j)
      (direction a b Y i j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (direction a b Y i j)).const_add (Y i j)
  simpa only [zero_smul,add_zero] using hy.fun_mul (h i j)

theorem Covariant.simultaneous {L : Polynomial p q} (h : Covariant L) :
    Simultaneous (marked L) := by
  intro a b hab X Y Z
  let B (t : ℂ) i j := pairWith (Z + t • direction a b Z)
    (L (X + t • direction a b X) i j)
  have express (X Y Z : Mat p q) :
      marked L X Y Z = pairWith Y (fun i j ↦ pairWith Z (L X i j)) := by
    simp only [marked, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, act_apply, pairWith]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    congr 1
    rw [sum_comm]
    simp only [mul_comm]
  simp_rw [express]
  have hz : pairWith Y 0 = 0 := by simp [pairWith]
  nth_rw 1 [← hz]
  apply pair_deriv a b Y B
  intro i j
  let C l k := (0 : ℂ) - (if j = a then L X i b l k else 0) +
      (if i = b then L X a j l k else 0)
  have hc : (0 : ℂ) - (if j = a then B 0 i b else 0) + (if i = b then B 0 a j else 0) =
      pairWith Z C := by
    by_cases hj : j = a <;> by_cases hi : i = b <;>
      simp [C,B,pairWith,hj,hi,mul_add,sum_add_distrib]
  simp only [Pi.zero_apply]
  rw [hc]
  apply pair_deriv a b Z (fun t ↦ L (X + t • direction a b X) i j)
  intro l k
  convert h a b hab X i j l k using 1
  simp only [C,zero_smul,add_zero,coupled_apply,Pi.zero_apply,LinearMap.zero_apply,
    Pi.add_apply,Pi.sub_apply,ite_apply]
  abel


private theorem Path.rescale {r s u : ℕ} {F : Triple p q (Mat p q)}
    (h : Path r s u F) (a b c : ℂ) (X Y Z : Mat p q) :
    F (a • X) (b • Y) (c • Z) = (a^r * b^s * c^u) • F X Y Z := by
  have hw {d} {A : Mat p q → Mat p q} (ha : Word d A) : A (a • X) = a^d • A X := by
    ext i j
    exact (ha.entry i j).rescale a X
  induction h with
  | plain h => simp [hw h]
  | y h _ ih | z h _ ih =>
    simp only [hw h, ih, smul_mul_assoc, mul_smul_comm, smul_smul, pow_add, pow_one]
    congr 1
    ring

theorem Traces.rescale {r s u : ℕ} {F : Triple p q ℂ} (h : Traces r s u F)
    (a b c : ℂ) (X Y Z : Mat p q) :
    F (a • X) (b • Y) (c • Z) = (a^r * b^s * c^u) * F X Y Z := by
  induction h with
  | constant => simp
  | mul ha _ ih =>
    simp only [ha.rescale,ih,Matrix.trace_smul,smul_eq_mul,pow_add]
    ring

theorem marked_rescale {n : ℕ} {L : Polynomial p q}
    (h : ∀ i j l k, Homogeneous n (fun X ↦ L X i j l k))
    (a b c : ℂ) (X Y Z : Mat p q) :
    marked L (a • X) (b • Y) (c • Z) = (a^n * b * c) * marked L X Y Z := by
  have hs (i j l k : Index p q) : L (a • X) i j l k = a^n * L X i j l k :=
    (h i j l k).rescale a X
  simp only [marked, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, act_apply, hs,
    Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
    sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  ring

def scale (a b c : ℂ) : Triple p q ℂ →ₗ[ℂ] Triple p q ℂ :=
  ⟨⟨fun F X Y Z ↦ F (a • X) (b • Y) (c • Z), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

end Upq.Kernel
namespace Upq.External
open Upq.Kernel

/-- Le Bruyn–Procesi, in the scalar polynomial realization for the two
vertices. The group is connected, so invariance is tested on its Lie
algebra. The degrees in the cycle expression are unrestricted. -/
axiom traceGenerators {p q n : ℕ} (L : Kernel.Polynomial p q)
    (hh : ∀ i j l k, Homogeneous n (fun X ↦ L X i j l k))
    (he : Simultaneous (marked L)) :
    marked L ∈ Submodule.span ℂ {F | ∃ r s u, Traces r s u F}

/-- The component of degree (n,1,1) of the scalar invariant. -/
theorem traceTheorem {p q n : ℕ} (L : Kernel.Polynomial p q)
    (hh : ∀ i j l k, Homogeneous n (fun X ↦ L X i j l k)) (he : Covariant L) :
    marked L ∈ Submodule.span ℂ {F | Traces n 1 1 F} := by
  have hz (a b c : ℂ) : scale a b c (marked L) = (a^n * b * c) • marked L := by
    funext X Y Z
    exact marked_rescale hh a b c X Y Z
  have ht {r s u} {F : Triple p q ℂ} (h : Traces r s u F) (a b c : ℂ) :
      scale a b c F = (a^r * b^s * c^u) • F := by
    funext X Y Z
    exact h.rescale a b c X Y Z
  have hx := graded_span (fun t ↦ scale (p := p) (q := q) t 1 1)
    (fun r ↦ {F | ∃ s u, Traces r s u F})
    (by rintro r F ⟨s,u,h⟩ t; simpa using ht h t 1 1)
    (z := marked L) (n := n) (fun t ↦ by simpa using hz t 1 1)
    (traceGenerators L hh he.simultaneous)
  have hy := graded_span (fun t ↦ scale (p := p) (q := q) 1 t 1)
    (fun s ↦ {F | ∃ u, Traces n s u F})
    (by rintro s F ⟨u,h⟩ t; simpa using ht h 1 t 1)
    (z := marked L) (n := 1) (fun t ↦ by simpa using hz 1 t 1) hx
  exact graded_span (fun t ↦ scale (p := p) (q := q) 1 1 t)
    (fun u ↦ {F | Traces n 1 u F}) (fun _ _ h t ↦ by simpa using ht h 1 1 t)
    (z := marked L) (n := 1) (fun t ↦ by simpa using hz 1 1 t) hy

end Upq.External
