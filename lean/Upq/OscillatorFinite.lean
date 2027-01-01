import Upq.OscillatorEvaluation
import Upq.OscillatorGeneration
import Upq.OscillatorAdmissible
import Upq.FiniteGeneratingSpace

/-! # Finite generation of the full lift by one source type -/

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
open Langlands.RealCoveringGroups Upq.Compact PolynomialSpace Submodule
namespace Stage.Actions
variable {F : Stage S r s} (A : F.Actions)

/-- A single highest vector of the source suffices. Only the polynomials of
its least degree are needed to generate the full lift. -/
def GeneratesSource (a b : ℤ) : Prop :=
  ∀ (μ : D.Weight) (x : D.X.V), x ∈ highest D.unitAction μ → x ≠ 0 →
    ∀ N : Submodule ℂ F.J.lift.V, F.J.G.StableLie F.J.lift N →
      (∀ u ∈ F.E.poly.grade (degree a b μ.val) ⊓ highest A.U μ, eval (F := F) x u ∈ N) →
      N = ⊤

theorem finite_generation (hg : A.GeneratesSource a b)
    (hf : ∀ d, FiniteDimensional ℂ (F.E.poly.grade d)) :
    IsFinitelyGeneratedLieAction F.J.lift.action := by
  obtain ⟨x,hx,hn⟩ := (D.G.occurs_iff_highest D.X D.hc D.τ).mp D.lowest.1
  let V := F.E.poly.grade (degree a b D.τ.val)
  let _ := hf (degree a b D.τ.val)
  apply F.J.G.generated_of_finite F.J.lift (V.map (eval (F := F) x))
  intro N hs h
  exact hg D.τ x hx hn N hs fun u hu ↦ h ⟨u,hu.1,rfl⟩

end Stage.Actions

namespace Joint.Polynomial
variable {W : Joint D r s} (L : W.Polynomial a b)

theorem finite_grade (d : ℝ) : FiniteDimensional ℂ (L.grade d) := by
  unfold grade
  rw [← Submodule.map_equiv_eq_comap_symm]
  let _ := Grid.layer_finite D.p D.q r s d
  infer_instance

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem generatesSource (h : (r:ℤ)-s = a-b) (M : L.Infinitesimal)
    (hd : Differentiates D S.matrix D.X.action) (N : L.Noncompact) :
    (L.actions h M hd).GeneratesSource a b := by
  intro μ x hx hn V hs hv
  apply (L.actions h M hd).eval_total hx hn V
  apply L.source_generation h N μ (V.comap (Stage.Actions.eval (F := L.stage h M hd) x)) (fun u hu ↦ hv u hu)
  intro Z u hu
  change W.tensor.map (W.pure (W.B.action Z u) x) ∈ V
  rw [← W.pure_target]
  have he := (morphism_intertwines W.tensor.projection).1 Z (W.pure u x)
  exact he.symm ▸ hs Z _ (show W.tensor.map (W.pure u x) ∈ V from hu)

end Joint.Polynomial
end Upq.Oscillator
end
