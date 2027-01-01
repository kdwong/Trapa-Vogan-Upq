import Upq.GridColumnAdjoint
import Upq.OscillatorGeneration

/-! # Adjointness of the target action for arbitrary source group elements -/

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

open PolynomialSpace Upq.Compact Finset

variable {p q : ℕ}

theorem generator_sum (G : UnitaryPair p q) (Z : G.g) :
    Z = ∑ i : Index p q, ∑ j : Index p q, G.coords.lie Z (finSumFinEquiv i) (finSumFinEquiv j) •
      G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j) := by
  refine (G.coords.generator_expansion Z).trans ?_
  rw [← Equiv.sum_comp finSumFinEquiv]
  exact sum_congr rfl fun _ _ ↦ (Equiv.sum_comp finSumFinEquiv _).symm

theorem adjoint_of_units (G : UnitaryPair p q) (T : Representations.{0} G.pair)
    {B : Sesqui T.V} (h : TensorPair.UnitAdjoint (G.units T) sign B) (Z : G.g) (u v : T.V) :
    B (T.action Z u) v = B u (-(T.action (G.context.conjugation.lie Z) v)) := by
  have hs (i : Index p q) :
      UnitaryMatrixCoordinates.rowSign p q (finSumFinEquiv i) = sign i := by
    cases i <;> simp [UnitaryMatrixCoordinates.rowSign,UnitarySection.row,sign]
  rw [generator_sum G Z]
  simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,
    G.coords.conjugate_generator,hs,neg_smul,smul_neg,← sum_neg_distrib,map_neg,LinearMap.neg_apply,neg_neg]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
    simpa only [UnitaryPair.units,map_smul] using
      congrArg (fun z ↦ conj (G.coords.lie Z (finSumFinEquiv i) (finSumFinEquiv j)) • z) (h i j u v)

namespace Joint.Polynomial
open Grid
variable {W : Joint D r s} (L : W.Polynomial a b)

theorem invariant (N : L.Noncompact) (g : RealGroup D.p D.q) (Z : W.G.g) (u v : W.B.V) :
    L.ω g (W.B.action Z u) v = L.ω g u (-(W.B.action (W.G.context.conjugation.lie Z) v)) := by
  refine adjoint_of_units W.G W.B ?_ Z u v
  intro c d x y
  obtain ⟨f,rfl⟩ := L.basis.surjective x
  obtain ⟨k,rfl⟩ := L.basis.surjective y
  have he := action_columns L.target_rows N.target (by omega)
  rw [he,he,← L.basis.map_smul,L.eval,L.eval]
  exact (covariant a b g).adjoint _ c d f k

end Joint.Polynomial
end Upq.Oscillator
end
