import Upq.GridWeights
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # The ordinary grading and the two compact actions -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace Upq.Compact MvPolynomial Finset

namespace Grid
variable {p q : ℕ}

abbrev layer (p q r s : ℕ) (d : ℝ) := weightedHomogeneousSubmodule ℂ (1 : Slot p q r s → ℝ) d

theorem mem_layer (f : Poly p q r s) (d : ℝ) :
    f ∈ layer p q r s d ↔ Homogeneous d f := by
  have hw (m : Expo p q r s) : Finsupp.weight (1 : Slot p q r s → ℝ) m = (m.degree : ℝ) := by
    change _ = ((m.sum (fun _ k ↦ k) : ℕ) : ℝ)
    simp [Finsupp.weight_apply,Finsupp.sum]
  simp only [layer,mem_weightedHomogeneousSubmodule,IsWeightedHomogeneous,hw,
    Homogeneous,mem_support_iff]

theorem move_mem {f : Poly p q r s} {d : ℝ}
    (hf : f ∈ layer p q r s d) (u v) : move u v f ∈ layer p q r s d := by
  rw [layer,mem_weightedHomogeneousSubmodule] at hf ⊢
  have hh := (isWeightedHomogeneous_X (R := ℂ) (1 : Slot p q r s → ℝ) u).mul
    (hf.pderiv (i := v) (n' := d - 1) (sub_add_cancel _ _))
  simpa [move] using hh

theorem row_mem {f : Poly p q r s} {d : ℝ} (hf : f ∈ layer p q r s d) (i j) :
    row i j f ∈ layer p q r s d := by
  apply Submodule.sum_mem
  intro k _
  split
  · exact move_mem hf _ _
  · exact Submodule.neg_mem _ (move_mem hf _ _)

theorem col_mem {f : Poly p q r s} {d : ℝ} (hf : f ∈ layer p q r s d) (i j) :
    col i j f ∈ layer p q r s d := by
  apply Submodule.sum_mem
  intro k _
  split
  · exact move_mem hf _ _
  · exact Submodule.neg_mem _ (move_mem hf _ _)

end Grid
end Upq.Oscillator
end
