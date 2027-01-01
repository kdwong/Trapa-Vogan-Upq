import Upq.OscillatorCharacter
import Upq.HarmonicFrames
import Upq.OscillatorSpectrum
import Upq.LowestShape

/-! # Lowest polynomial degrees and the joint compact type -/

noncomputable section
open ClassicalFPP Finset
namespace Upq
variable {p q r s : ℕ} {a b : ℤ}

theorem Shape.size_ofWeight (μ : Dominant p q) : (ofWeight a b μ).size = degree a b μ.val := by
  have he (i : Index p q) :
      |entry (ofWeight a b μ).pos.val i| + |entry (ofWeight a b μ).neg.val i| =
        |entry μ.val i - entry (vacuum p q a b) i| := by
    rw [ofWeight_pos,ofWeight_neg]
    rcases le_total (entry μ.val i - entry (vacuum p q a b) i) 0 with h | h
    · simp [max_eq_right h,min_eq_left h]
    · simp [max_eq_left h,min_eq_right h]
  unfold degree
  rw [← sum_congr rfl (fun i _ ↦ he i),sum_add_distrib,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [entry_top,entry_bottom,size]
  ring

/-- A constituent in the least degree must have exactly the positive
and negative partitions of the source weight. -/
theorem Shape.unique_first (G : UnitaryPair p q) {Q : Shape p q}
    (hr : p+q ≤ r) (hs : p+q ≤ s) {μ : Dominant p q} (hm : 0 < Q.multiplicity G a b μ)
    (hd : degree 0 (q-p) (Q.target r s).val ≤ degree a b μ.val) :
    Q.target r s = (ofWeight a b μ).target r s := by
  let R := ofWeight a b μ
  have hi := (Q.inside_of_mult G a b hm).contained (r := r) (s := s)
  have h (i) := part_abs (hi i).1 (hi i).2
  have hle := fun i (_ : i ∈ (univ : Finset (Index r s))) ↦ (h i).1
  rw [← size_ofWeight μ,← target_degree _ hr hs] at hd
  have he := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) hd)
  exact Subtype.ext (entry_injective (funext fun i ↦
    (sub_left_inj.mp ((h i).2 (he i (mem_univ _)))).symm))

end Upq
end

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule
namespace Stage
variable (F : Stage S r s)
variable {F} (A : F.Actions)

namespace Actions
def Lower (a b : ℤ) : Prop :=
  ∀ (μ : D.Weight) (d : ℝ), F.E.poly.grade d ⊓ highest A.U μ ≠ ⊥ → degree a b μ.val ≤ d

end Actions
end Stage
end Upq.Oscillator
end
