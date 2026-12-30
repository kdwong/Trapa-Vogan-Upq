import ClassicalFPP.SeparatingPointRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSmoothSubrepresentation

noncomputable section

open WithConv Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff

namespace ClassicalFPP.RationalComodule

variable {B E H K : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
  (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
  (hc : ∀ a : B, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun k ↦ (ε k).ofConv a))

include hc

/-- Evaluating a tensor against smooth coordinate functions is smooth. -/
theorem contMDiff_tensorComponent {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (t : Y ⊗[ℂ] B) :
    ContMDiff I 𝓘(ℝ, Y) ∞ (fun k ↦ LinearMap.tensorComponent (ε k).ofConv.toLinearMap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using
      (contMDiff_const : ContMDiff I 𝓘(ℝ, Y) ∞ (fun _ : K ↦ (0 : Y)))
  | add x y hx hy =>
    apply (hx.add hy).congr
    intro k
    exact map_add (LinearMap.tensorComponent (ε k).ofConv.toLinearMap) x y
  | tmul v a =>
    let L : ℂ →L[ℝ] Y := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
    apply (L.contMDiff.comp (hc a)).congr
    intro k
    exact LinearMap.tensorComponent_tmul (ε k).ofConv.toLinearMap v a

/-- Every orbit in a normed rational representation is smooth when its coordinates are smooth. -/
theorem contMDiff_restriction_orbit {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (c : TauCeti.Comodule ℂ B Y) (v : Y) :
    ContMDiff I 𝓘(ℝ, Y) ∞ (fun k ↦ ((pointRepresentation c).comp ε) k v) :=
  contMDiff_tensorComponent I ε hc (c.coact v)

/-- Finite-dimensional rational representations are smooth in their canonical topology. -/
theorem isSmoothFiniteRepresentation_of_coordinates {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ B V) :
    IsSmoothFiniteRepresentation (I := I) inferInstance ((pointRepresentation c).comp ε) := by
  let e := (Module.finBasis ℂ V).equivFun
  apply (isSmoothFiniteRepresentation_iff_contMDiff inferInstance _ e).mpr
  intro v
  change ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℂ V) → ℂ) ∞
    (fun k ↦ e (LinearMap.tensorComponent (ε k).ofConv.toLinearMap (c.coact v)))
  apply (contMDiff_tensorComponent I ε hc
    (TensorProduct.map e.toLinearMap (LinearMap.id) (c.coact v))).congr
  intro k
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
  rfl

end ClassicalFPP.RationalComodule
