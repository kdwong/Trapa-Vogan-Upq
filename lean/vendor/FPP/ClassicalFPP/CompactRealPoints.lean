import ClassicalFPP.ComplexPointHom
import ClassicalFPP.ComplexCoordinateConjugation
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import ClassicalFPP.RationalPointSmoothness
import ClassicalFPP.RationalSmoothLocallyFinite
import ClassicalFPP.RationalCompactForms
import LanglandsLean.AlgebraicGeometry.RealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsAtlas

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme WithConv
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped CategoryTheory.MonObj TensorProduct Manifold ContDiff

namespace ClassicalFPP.CompactRealPoints

universe u

variable (A₀ : Type) [CommRing A₀] [HopfAlgebra ℝ A₀]

set_option quotPrecheck false

local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "χ" => (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm

private local instance pointTopology : TopologicalSpace K := realPointsTopology X
private local instance pointTopologicalGroup : IsTopologicalGroup K := realPoints_isTopologicalGroup (G := X)
private local instance pointT2 : T2Space K := realPoints_t2Space X

/-- The original real spectrum points act by their actual complexified evaluations. -/
def pointHom : K →* WithConv (A →ₐ[ℂ] ℂ) :=
  (complexPointHom A₀).comp (χ).toMonoidHom

@[simp] theorem pointHom_apply (p : K) :
    (pointHom A₀ p).ofConv = complexPoint A₀ (χ p).ofConv := rfl

/-- Complexified regular functions are continuous in the original regular-function topology. -/
theorem continuous_evaluation (a : A) : Continuous (fun p : K ↦ (pointHom A₀ p).ofConv a) :=
  continuous_complexPointFamily (fun p : K ↦ (χ p).ofConv)
    (fun b ↦ continuous_spec_coordinate A₀ b) a


/-- Evaluation of complexified regular functions on the original real points. -/
def regularEvaluation : A →ₐ[ℂ] C(K, ℂ) where
  toFun a := ⟨fun p ↦ (pointHom A₀ p).ofConv a, continuous_evaluation A₀ a⟩
  map_one' := ContinuousMap.ext fun p ↦ map_one (pointHom A₀ p).ofConv
  map_mul' a b := ContinuousMap.ext fun p ↦ map_mul (pointHom A₀ p).ofConv a b
  map_zero' := ContinuousMap.ext fun p ↦ map_zero (pointHom A₀ p).ofConv
  map_add' a b := ContinuousMap.ext fun p ↦ map_add (pointHom A₀ p).ofConv a b
  commutes' z := ContinuousMap.ext fun p ↦ (pointHom A₀ p).ofConv.commutes z

@[simp] theorem regularEvaluation_apply (a : A) (p : K) :
    regularEvaluation A₀ a p = (pointHom A₀ p).ofConv a := rfl

/-- On compact real points, the complexified coordinate algebra is uniformly dense
in the continuous functions. -/
theorem denseRange_regularEvaluation [CompactSpace K] : DenseRange (regularEvaluation A₀) := by
  let e := regularEvaluation A₀
  let τ := (CoordinateConjugation.complexification A₀).equiv
  have hstar (a : A) : e (τ a) = star (e a) := by
    apply ContinuousMap.ext
    intro p
    change (pointHom A₀ p).ofConv (τ a) = star ((pointHom A₀ p).ofConv a)
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, star_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, star_add, ha, hb]
    | tmul z a =>
      change (pointHom A₀ p).ofConv ((CoordinateConjugation.complexification A₀).equiv
        (z ⊗ₜ[ℝ] a)) = _
      rw [CoordinateConjugation.complexification_tmul, pointHom_apply, complexPoint_tmul,
        complexPoint_tmul, star_mul]
      simp only [Complex.star_def, Complex.conj_ofReal]
      exact mul_comm _ _
  let R : StarSubalgebra ℂ C(K, ℂ) :=
    { e.range with star_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨τ a, hstar a⟩ }
  have hsep : R.SeparatesPoints := by
    intro p q hpq
    by_contra! h
    apply hpq
    apply (χ).injective
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    have ha := h (e ((1 : ℂ) ⊗ₜ[ℝ] a)) ⟨e ((1 : ℂ) ⊗ₜ[ℝ] a), ⟨_, rfl⟩, rfl⟩
    have hc : ((χ p).ofConv a : ℂ) = ((χ q).ofConv a : ℂ) := by
      simpa only [e, regularEvaluation_apply, pointHom_apply, complexPoint_tmul, one_mul] using ha
    exact Complex.ofReal_injective hc
  have hclosure := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints R hsep
  change Dense (R : Set C(K, ℂ))
  rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, hclosure]
  rfl

theorem continuous_subgroup_evaluation (S : Subgroup K) (a : A) :
    Continuous (fun p : S ↦ (pointHom A₀ (p : K)).ofConv a) :=
  (continuous_evaluation A₀ a).comp continuous_subtype_val

/-- Separation on a real subgroup is exactly separation of the real coordinate functions. -/
theorem subgroup_separating_iff (S : Subgroup K) :
    SeparatingPointFamily (fun p : S ↦ (pointHom A₀ (p : K)).ofConv) ↔
      ∀ a b : A₀, (∀ p : S, (χ (p : K)) a = (χ (p : K)) b) → a = b :=
  complexPointFamily_separating_iff (fun p : S ↦ (χ (p : K)).ofConv)

/-- A compact subgroup separating the real coordinates makes the complexified Hopf algebra linearly reductive. -/
theorem isLinearlyReductive_of_realSeparation (S : Subgroup K)
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (hS : ∀ a b : A₀, (∀ p : S, (χ (p : K)) a = (χ (p : K)) b) → a = b) :
    IsLinearlyReductive.{u} A :=
  CompactHecke.isLinearlyReductive_of_compactPoints ((pointHom A₀).comp S.subtype)
    (continuous_subgroup_evaluation A₀ S) ((subgroup_separating_iff A₀ S).mpr hS)

/-- Positive invariant forms on finite-dimensional rational representations require no separation assumption. -/
theorem exists_positive_invariant_form (S : Subgroup K)
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ A V) :
    ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ k : S, ∀ v w, p (atPoint (pointHom A₀ k).ofConv c v)
        (atPoint (pointHom A₀ k).ofConv c w) = p v w) ∧
      ∀ v, v ≠ 0 → 0 < (p v v).re :=
  exists_positive_invariant_form_of_compactPoints ((pointHom A₀).comp S.subtype)
    (continuous_subgroup_evaluation A₀ S) c

private local instance complexModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance complexScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

section Smooth

variable [hSmooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A₀)))]

include hSmooth

private local instance sourceSmooth : Smooth (X ↘ Spec (.of ℝ)) := hSmooth

private local instance pointChartedSpace :
    ChartedSpace (Fin (realPointsDimension X) → ℝ) K := realPointsChartedSpace X

local notation "Iₖ" => 𝓘(ℝ, Fin (realPointsDimension X) → ℝ)

/-- Complexified regular functions are smooth on the original real-point atlas. -/
theorem contMDiff_evaluation (a : A) :
    ContMDiff Iₖ 𝓘(ℝ, ℂ) ∞ (fun p : K ↦ (pointHom A₀ p).ofConv a) := by
  have hreal (b : A₀) : ContMDiff Iₖ 𝓘(ℝ, ℝ) ∞ (fun p : K ↦ (χ p).ofConv b) := by
    simpa only [spec_coordinate_eq_evaluation] using
      contMDiff_realPointsEvaluation X ((ΓSpecIso (.of A₀)).inv b)
  exact contMDiff_complexPointFamily Iₖ (fun p : K ↦ (χ p).ofConv) hreal a

/-- Every finite-dimensional rational representation is smooth on these same real points. -/
theorem isSmoothFiniteRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (c : TauCeti.Comodule ℂ A V) :
    IsSmoothFiniteRepresentation (I := Iₖ) inferInstance ((pointRepresentation c).comp (pointHom A₀)) :=
  isSmoothFiniteRepresentation_of_coordinates Iₖ (pointHom A₀) (contMDiff_evaluation A₀) c

/-- Arbitrary rational representations restrict to smooth locally finite representations. -/
theorem isSmoothLocallyFinite {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) :
    IsSmoothLocallyFinite (I := Iₖ) ((pointRepresentation c).comp (pointHom A₀)) :=
  isSmoothLocallyFinite_of_coordinates Iₖ (pointHom A₀) (contMDiff_evaluation A₀) c

end Smooth
end ClassicalFPP.CompactRealPoints
