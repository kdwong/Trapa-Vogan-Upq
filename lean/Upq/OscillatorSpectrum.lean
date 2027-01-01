import Upq.OscillatorReciprocity
import Upq.ShapeRecovery

/-! # Highest weights in the target polynomial space -/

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

/-- A target highest weight in the invariant space already occurs
in the oscillator factor before tensoring with the contragredient. -/
theorem occurs {η : Dominant r s} (h : F.W.initial η ≠ ⊥) :
    highest F.E.poly.E η ≠ ⊥ := by
  intro he
  have ht : F.J.G.hw F.J.B η ≤ ⊥ := by
    refine Split.highest_images F.E.poly.rational (F.J.G.differential_decomposition F.J.B).1 _
      F.intertwines ?_ η ⊥ ?_
    · refine F.E.span.trans (span_le.mpr ?_)
      rintro _ ⟨u,x,rfl⟩
      exact subset_span ⟨x,u,rfl⟩
    · intro x u hu
      rw [he,mem_bot] at hu
      rw [hu,map_zero]
      exact zero_mem _
  apply h
  apply eq_bot_iff.mpr
  intro v hv
  have hx := ht (F.compact.map_highest hv.2)
  exact (mem_bot _).mpr (F.injective (((mem_bot _).mp hx).trans (map_zero F.ι).symm))

theorem seeSaw (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s)
    (hc : F.J.lift.IsHarishChandra) (hg : A.Generated)
    (hf : ∀ η : Dominant r s, highest F.E.poly.E η ≠ ⊥ → Fits D.p D.q η.val)
    (a b : ℤ) : (F.fock a b).SeeSaw :=
  ⟨hc,fun η h ↦ (hf η (occurs h)).shape hr hs,F.evaluates a b,A.reciprocity hg a b⟩

end Actions
end Stage
end Upq.Oscillator
end
