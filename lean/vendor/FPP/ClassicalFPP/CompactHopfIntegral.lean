import ClassicalFPP.CompactHomAveraging
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open WithConv MeasureTheory TopologicalSpace
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

universe u

variable {K C : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommRing C] [HopfAlgebra ℂ C]

private def compactProbabilityHaar : Measure K :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts K)

private instance : Measure.IsHaarMeasure (compactProbabilityHaar (K := K)) :=
  Measure.isHaarMeasure_haarMeasure _

private instance : IsProbabilityMeasure (compactProbabilityHaar (K := K)) :=
  ⟨Measure.haarMeasure_self⟩

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "μ" => compactProbabilityHaar (K := K)

variable (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
  (hc : ∀ a : C, Continuous fun k ↦ (ε k).ofConv a)

omit [T2Space K] in
include hc in
private theorem compact_coefficient_integrable (a : C) :
    Integrable (fun k ↦ (ε k).ofConv a) μ :=
  (hc a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integration of coordinate functions over a compact subgroup, with total mass one. -/
def compactIntegral : C⋆ := toConv
  { toFun := fun a ↦ ∫ k, (ε k).ofConv a ∂μ
    map_add' := fun a b ↦ by
      simp only [map_add]
      exact integral_add (compact_coefficient_integrable ε hc a) (compact_coefficient_integrable ε hc b)
    map_smul' := fun z a ↦ by simp only [map_smul, integral_smul, RingHom.id_apply] }

theorem compactIntegral_one : compactIntegral ε hc (1 : C) = 1 := by
  simp [compactIntegral]

private def compactLeftTranslate (k : K) : C →ₗ[ℂ] C :=
  (LinearMap.tensorComponent (ε k).ofConv.toLinearMap).comp
    ((TensorProduct.comm ℂ C C).toLinearMap.comp Coalgebra.comul)

omit [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] in
private theorem compactLeftTranslate_eval (k g : K) (a : C) :
    (ε g).ofConv (compactLeftTranslate ε k a) = (ε (k * g)).ofConv a := by
  rw [map_mul]
  change _ = (toConv ((ε k) * (ε g)).ofConv.toLinearMap).ofConv a
  rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_apply]
  change (ε g).ofConv (LinearMap.tensorComponent (ε k).ofConv.toLinearMap
    (TensorProduct.comm ℂ C C (Coalgebra.comul a))) = _
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [LinearMap.tensorComponent_tmul]

private theorem compactIntegral_translate (k : K) (a : C) :
    compactIntegral ε hc (compactLeftTranslate ε k a) = compactIntegral ε hc a := by
  change (∫ g, (ε g).ofConv (compactLeftTranslate ε k a) ∂μ) = _
  simp only [compactLeftTranslate_eval]
  exact integral_mul_left_eq_self (fun g ↦ (ε g).ofConv a) k

private theorem compactIntegral_exchange (k : K) (t : C ⊗[ℂ] C) :
    (ε k).ofConv (LinearMap.tensorComponent (compactIntegral ε hc).ofConv t) =
      (compactIntegral ε hc).ofConv (LinearMap.tensorComponent (ε k).ofConv.toLinearMap
        (TensorProduct.comm ℂ C C t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]

private theorem conv_apply_eq_component (f g : C⋆) (a : C) :
    (f * g) a = f.ofConv (LinearMap.tensorComponent g.ofConv (Coalgebra.comul a)) := by
  rw [LinearMap.convMul_apply]
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]

include hc in
/-- Compact averaging is a normalized Hopf integral when the compact points separate the algebra. -/
theorem compactIntegral_isLeftIntegral
    (hsep : ∀ a b : C, (∀ k, (ε k).ofConv a = (ε k).ofConv b) → a = b) :
    IsLeftIntegral (compactIntegral ε hc) := by
  have havg (a : C) : LinearMap.tensorComponent (compactIntegral ε hc).ofConv
      (Coalgebra.comul a) = compactIntegral ε hc a • (1 : C) := by
    apply hsep
    intro k
    rw [compactIntegral_exchange]
    change compactIntegral ε hc (compactLeftTranslate ε k a) = _
    rw [compactIntegral_translate]
    simp
  intro f
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  change (f * compactIntegral ε hc) a = f (1 : C) * compactIntegral ε hc a
  rw [conv_apply_eq_component, havg, map_smul]
  exact mul_comm _ _

include hc in
/-- A compact subgroup that separates the coordinate algebra implies linear reductivity. -/
theorem isLinearlyReductive_of_compactPoints
    (hsep : ∀ a b : C, (∀ k, (ε k).ofConv a = (ε k).ofConv b) → a = b) :
    RationalComodule.IsLinearlyReductive.{u} C :=
  isLinearlyReductive_of_normalizedIntegral
    (fun a b h ↦ hsep a b fun k ↦ h (ε k).ofConv) (compactIntegral ε hc)
    (compactIntegral_isLeftIntegral ε hc hsep) (compactIntegral_one ε hc)

end ClassicalFPP.CompactHecke
