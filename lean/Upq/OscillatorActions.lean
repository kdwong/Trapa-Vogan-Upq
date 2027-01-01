import Upq.OscillatorStage
import Upq.HighestImages

/-! # The two compact actions on the polynomial tensors -/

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

/-- The diagonal source action on the tensor with the contragredient,
expressed through the invariant Hermitian form of the source. -/
structure Actions where
  σ : D.G.g →ₗ⁅ℂ⁆ Module.End ℂ F.E.Y
  rational : Rational (fun i j ↦ σ (generator (D := D) i j))
  joint : ∀ Z u x, F.J.ρ Z (F.E.pure u x) = F.E.pure (σ Z u) x +
    F.E.pure u (D.X.action (D.G.context.conjugation.lie Z) x)
  stable : ∀ d, Stable (fun i j ↦ σ (generator (D := D) i j)) (F.E.poly.grade d)

theorem source_rational : Rational F.sourceAction :=
  (D.G.differential_decomposition F.J.source).1

variable {F} (A : F.Actions)

namespace Actions

abbrev U : Compact.Action D.p D.q F.E.Y :=
  fun i j ↦ A.σ (generator (D := D) i j)

theorem conjugate_generator (i j : Index D.p D.q) (h : sign i = sign j) :
    D.G.context.conjugation.lie (generator (D := D) i j) = -generator (D := D) j i := by
  have hs (k : Index D.p D.q) :
      UnitaryMatrixCoordinates.rowSign D.p D.q (finSumFinEquiv k) = sign k := by
    cases k <;> simp [UnitaryMatrixCoordinates.rowSign,UnitarySection.row,sign]
  rw [generator,generator,D.G.coords.conjugate_generator,hs,hs,h,sign_sq,neg_smul,one_smul]

theorem pure_action (i j : Index D.p D.q) (h : sign i = sign j) (v : F.E.Y) (x : D.X.V) :
    F.sourceAction i j (F.E.pure v x) =
      F.E.pure (A.U i j v) x - F.E.pure v (D.unitAction j i x) := by
  rw [sourceAction,Joint.sourceAction,A.joint,conjugate_generator i j h,map_neg,LinearMap.neg_apply,map_neg]
  exact (sub_eq_add_neg _ _).symm

include A in
theorem stable_tensors (d : ℝ) : Stable F.sourceAction (F.tensors (F.E.poly.grade d)) := by
  intro i j hij v hv
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨u,hu,x,rfl⟩ := hv
    rw [A.pure_action i j hij]
    exact sub_mem (subset_span ⟨_,A.stable d i j hij u hu,_,rfl⟩) (subset_span ⟨u,hu,_,rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [map_smul]; exact smul_mem _ c hx

theorem stable_highest (η : Dominant r s) :
    Stable F.sourceAction (F.J.G.hw F.J.B η) := by
  intro i j _ v hv
  have he : Intertwines (F.J.G.units F.J.B) (F.J.G.units F.J.B) (F.sourceAction i j) :=
    fun _ _ ↦ (F.J.commute _ _ _).symm
  exact he.map_highest hv

end Actions
end Stage
end Upq.Oscillator
end
