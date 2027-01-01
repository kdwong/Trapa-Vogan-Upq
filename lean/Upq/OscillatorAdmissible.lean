import Upq.AdmissibleHighest
import Upq.HarmonicOrthogonality
import Upq.OscillatorSpectrum

/-! # Admissibility of the full algebraic lift -/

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
open Upq.Compact PolynomialSpace Submodule
namespace Stage.Actions
variable {F : Stage S r s} (A : F.Actions)

theorem finite_initial (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s)
    (hf : ∀ η : Dominant r s, highest F.E.poly.E η ≠ ⊥ → Fits D.p D.q η.val)
    (hc : (F.fock a b).SchurDecomposition) (η : Dominant r s) :
    FiniteDimensional ℂ (F.W.initial η) := by
  by_cases h : F.W.initial η = ⊥
  · rw [h]; infer_instance
  obtain ⟨Q,rfl⟩ := (hf η (occurs h)).shape hr hs
  obtain ⟨e,_⟩ := hc.cauchy Q
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem admissible (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s)
    (hg : A.Generated)
    (hf : ∀ η : Dominant r s, highest F.E.poly.E η ≠ ⊥ → Fits D.p D.q η.val)
    (hc : (F.fock a b).SchurDecomposition) :
    FiniteTypeMultiplicities F.J.lift.coaction := by
  apply F.J.G.admissible_of_highest F.J.lift
  intro η
  let _ := finite_initial hr hs hf hc η
  exact Submodule.finiteDimensional_of_le (A.onto hg η)

end Stage.Actions
end Upq.Oscillator
end
