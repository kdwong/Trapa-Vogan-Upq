import Upq.GridOperators
import Upq.OscillatorConstruction

/-! # Noncompact operators and generation for both members of the dual pair -/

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

namespace Joint.Polynomial
open Grid
variable {W : Joint D r s} (L : W.Polynomial a b)

/-- The two noncompact matrix units for a pair of coordinates of
opposite sign act by quadratic multiplication minus contraction. -/
structure Noncompact : Prop where
  source : ColumnsAct (Grid.transpose.trans L.basis) (D.G.units W.source)
  target : ColumnsAct L.basis (W.G.units W.B)

theorem source_rows (h : (r:ℤ)-s = a-b) : Rows L.basis (D.G.units W.source) a b := by
  intro i j hij f
  rw [← source_constant h]
  exact L.source _ _ hij f

theorem target_rows : Rows (Grid.transpose.trans L.basis) (W.G.units W.B) 0 (D.q-D.p) := by
  intro i j hij f
  rw [LinearEquiv.trans_apply,L.target _ _ hij,target_constant,transpose_row,
    LinearEquiv.trans_apply,Grid.transpose.map_add,Grid.transpose.map_smul]

theorem source_intertwines (i j : Index r s) :
    Intertwines (D.G.units W.source) (D.G.units W.source) (W.G.units W.B i j) :=
  fun _ _ ↦ W.commute _ _ _

theorem target_intertwines (i j : Index D.p D.q) :
    Intertwines (W.G.units W.B) (W.G.units W.B) (D.G.units W.source i j) :=
  fun _ _ ↦ (W.commute _ _ _).symm

theorem generated (h : (r:ℤ)-s = a-b) (M : L.Infinitesimal)
    (hd : Differentiates D S.matrix D.X.action) (N : L.Noncompact) :
    (L.actions h M hd).Generated := by
  intro η A ha hs
  apply L.target_rows.generate N.source (fun i j _ ↦ target_intertwines i j) η
  · intro f hf he
    apply ha
    refine ⟨(L.graded _ _).mpr ?_,hf⟩
    exact transpose_layer.mpr ((mem_layer _ _).mpr he)
  · exact fun i j _ ↦ hs (Stage.generator (D := D) i j)

theorem source_generation (h : (r:ℤ)-s = a-b) (N : L.Noncompact)
    (μ : D.Weight) (A : Submodule ℂ W.B.V)
    (ha : L.grade (degree a b μ.val) ⊓ highest (D.G.units W.source) μ ≤ A)
    (hs : ∀ Z, ∀ x ∈ A, W.B.action Z x ∈ A) : highest (D.G.units W.source) μ ≤ A :=
  (L.source_rows h).generate N.target (fun i j _ ↦ source_intertwines i j) μ A
    (fun f hf he ↦ ha ⟨(L.graded f _).mpr ((mem_layer _ _).mpr he),hf⟩)
    (fun i j _ ↦ hs (W.G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j)))

end Joint.Polynomial
end Upq.Oscillator
end
