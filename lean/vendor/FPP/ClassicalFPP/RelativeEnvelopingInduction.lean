import SharedGK.Modules.Basic
import ClassicalFPP.RelativeGradedKoszul
import ClassicalFPP.RationalInduction

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open Langlands.RealCoveringGroups TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  (H : LieSubalgebra ℂ g) (σ : H →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "R" => envelopingBalanceRelations H σ
local notation "N" => compactLieInductionRelations H σ

private abbrev inductionProjection : U ⊗[ℂ] V →ₗ[ℂ] compactLieInducedModule H σ :=
  (N).mkQ.restrictScalars ℂ

private theorem inductionProjection_balanced (u : U) (x : H) (v : V) :
    inductionProjection H σ ((u * ι (x : g)) ⊗ₜ[ℂ] v) = inductionProjection H σ (u ⊗ₜ[ℂ] σ x v) := by
  have h (a : U) (z : V) : inductionProjection H σ (a ⊗ₜ[ℂ] z) =
      a • compactLieInducedGenerator H σ z := by
    change (N).mkQ (a ⊗ₜ[ℂ] z) = a • (N).mkQ ((1 : U) ⊗ₜ[ℂ] z)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, h, mul_smul, compactLieInducedGenerator_intertwines]

private theorem toInduced_respects_balance :
    R ≤ LinearMap.ker ((inductionProjection H σ).comp (TensorProduct.comm ℂ V U).toLinearMap) := by
  rw [envelopingBalanceRelations, iSup_le_iff]
  intro x
  rw [LinearMap.range_le_ker_iff]
  apply TensorProduct.ext'
  intro v u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply, envelopingBalancing_tmul,
    map_sub, TensorProduct.comm_tmul, map_ι]
  exact sub_eq_zero.mpr (inductionProjection_balanced H σ u x v).symm

private theorem fromInduced_respects_balance :
    (N).restrictScalars ℂ ≤ LinearMap.ker ((R).mkQ.comp (TensorProduct.comm ℂ U V).toLinearMap) := by
  apply RationalInduction.relations_le_ker_of_balanced
  intro u x v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  have h := envelopingBalance_mkQ H σ v u (UniversalEnvelopingAlgebra.ι ℂ x)
  rwa [map_ι, UniversalEnvelopingAlgebra.lift_ι_apply] at h

/-- Interchanging tensor factors identifies the two presentations of enveloping induction. -/
def envelopingBalanceInducedEquiv :
    ((V ⊗[ℂ] U) ⧸ R) ≃ₗ[ℂ] compactLieInducedModule H σ := by
  let f := (R).liftQ ((inductionProjection H σ).comp (TensorProduct.comm ℂ V U).toLinearMap)
    (toInduced_respects_balance H σ)
  let i := ((N).restrictScalars ℂ).liftQ ((R).mkQ.comp (TensorProduct.comm ℂ U V).toLinearMap)
    (fromInduced_respects_balance H σ)
  refine LinearEquiv.ofLinearMap f i ?_ ?_
  · apply LinearMap.ext
    intro y
    obtain ⟨t, rfl⟩ := ((N).restrictScalars ℂ).mkQ_surjective y
    change inductionProjection H σ (TensorProduct.comm ℂ V U (TensorProduct.comm ℂ U V t)) =
      inductionProjection H σ t
    exact congrArg (inductionProjection H σ) ((TensorProduct.comm ℂ U V).symm_apply_apply t)
  · apply LinearMap.ext
    intro y
    obtain ⟨t, rfl⟩ := (R).mkQ_surjective y
    change (R).mkQ (TensorProduct.comm ℂ U V (TensorProduct.comm ℂ V U t)) = (R).mkQ t
    exact congrArg (R).mkQ ((TensorProduct.comm ℂ V U).symm_apply_apply t)

@[simp] theorem envelopingBalanceInducedEquiv_mkQ (v : V) (u : U) :
    envelopingBalanceInducedEquiv H σ ((R).mkQ (v ⊗ₜ[ℂ] u)) =
      inductionProjection H σ (u ⊗ₜ[ℂ] v) := rfl

local instance inductionRelativeChainsAddGroup (j : ℕ) : AddCommGroup (Chains g U j) :=
  TensorProduct.addCommGroup

section Exterior

variable (n : ℕ)

private abbrev envBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap



private abbrev qChain :
    Chains g U n →ₗ[ℂ] RelativeChains envelopingChainAction envBracket H.toSubmodule n :=
  (relativeChainRelations envelopingChainAction envBracket H.toSubmodule n).mkQ

/-- In exterior degree `n`, the relative enveloping chains have the usual form of an induced
module from the quotient exterior power. -/
def relativeEnvelopingInducedEquiv :
    RelativeChains envelopingChainAction envBracket H.toSubmodule n ≃ₗ[ℂ]
      compactLieInducedModule H (relativeExteriorAction H n) :=
  (relativeChainQuotientEquiv H.toSubmodule n envelopingChainAction envBracket
      (fun x y : H ↦ H.lie_mem x.property y.property)).trans
    ((Submodule.quotEquivOfEq _ _ (relativeDiagonal_eq_balance H n)).trans
      (envelopingBalanceInducedEquiv H (relativeExteriorAction H n)))

@[simp] theorem relativeEnvelopingInducedEquiv_mkQ (w : ⋀[ℂ]^n g) (u : U) :
    relativeEnvelopingInducedEquiv H n
      (qChain H n (w ⊗ₜ[ℂ] u)) =
      inductionProjection H (relativeExteriorAction H n)
        (u ⊗ₜ[ℂ] exteriorPower.map n H.toSubmodule.mkQ w) := by
  simp only [relativeEnvelopingInducedEquiv, LinearEquiv.trans_apply, qChain, Submodule.mkQ_apply]
  exact envelopingBalanceInducedEquiv_mkQ H (relativeExteriorAction H n)
    (exteriorPower.map n H.toSubmodule.mkQ w) u

end Exterior

private abbrev relativeEnvelopingBoundary (n : ℕ) :=
  relativeBoundary envelopingChainAction envBracket H.toSubmodule
    (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z) n

private theorem leftMul_compatible (a : U) (x : g) (v : U) :
    (LinearMap.mulLeft ℂ a) (envelopingChainAction x v) =
      envelopingChainAction ((LinearMap.id : g →ₗ[ℂ] g) x) ((LinearMap.mulLeft ℂ a) v) :=
  leftMultiplication_intertwines_envelopingChainAction a x v

private abbrev relativeLeftMul (a : U) :=
  mapRelativeChains envelopingChainAction envBracket envelopingChainAction envBracket
    LinearMap.id (LinearMap.mulLeft ℂ a) (fun _ _ ↦ rfl) (leftMul_compatible a)
    H.toSubmodule H.toSubmodule (fun _ hx ↦ hx)

private theorem relativeLeftMul_boundary (a : U) (n : ℕ) :
    (relativeLeftMul H a n).comp (relativeEnvelopingBoundary H n) =
      (relativeEnvelopingBoundary H n).comp (relativeLeftMul H a (n + 1)) :=
  relativeBoundary_natural envelopingChainAction envBracket envelopingChainAction envBracket
    LinearMap.id (LinearMap.mulLeft ℂ a) (fun _ _ ↦ rfl) (leftMul_compatible a)
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm)
    H.toSubmodule H.toSubmodule (fun _ hx ↦ hx)
    envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z)
    envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z) n

local notation "E" => relativeEnvelopingInducedEquiv H
local notation "Ind" => fun n ↦ compactLieInducedModule H (relativeExteriorAction H n)

private theorem inducedEquiv_relativeLeftMul (a : U) (n : ℕ)
    (z : RelativeChains envelopingChainAction envBracket H.toSubmodule n) :
    E n (relativeLeftMul H a n z) = a • E n z := by
  let M : Ind n →ₗ[ℂ] Ind n := (Algebra.lsmul ℂ ℂ (Ind n)) a
  let L := (E n).toLinearMap.comp ((relativeLeftMul H a n).comp (qChain H n))
  let R₁ := M.comp ((E n).toLinearMap.comp (qChain H n))
  have he : L = R₁ := by
    apply chainMap_ext
    intro v u
    change E n (relativeLeftMul H a n (qChain H n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u))) =
      a • E n (qChain H n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u))
    rw [relativeLeftMul, qChain, mapRelativeChains_mkQ, exteriorChainMap_apply]
    change E n (qChain H n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] (a * u))) =
      a • E n (qChain H n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u))
    rw [relativeEnvelopingInducedEquiv_mkQ, relativeEnvelopingInducedEquiv_mkQ]
    let Rind := compactLieInductionRelations H (relativeExteriorAction H n)
    let w := exteriorPower.map n H.toSubmodule.mkQ (exteriorPower.ιMulti ℂ n v)
    change Rind.mkQ ((a * u) ⊗ₜ[ℂ] w) = a • Rind.mkQ (u ⊗ₜ[ℂ] w)
    rw [← Rind.mkQ.map_smul, TensorProduct.smul_tmul', smul_eq_mul]
  obtain ⟨x, rfl⟩ := (relativeChainRelations envelopingChainAction envBracket H.toSubmodule n).mkQ_surjective z
  exact LinearMap.congr_fun he x

/-- The differential on the induced terms is linear over the ambient enveloping algebra. -/
def relativeInductionBoundary (n : ℕ) : Ind (n + 1) →ₗ[U] Ind n := by
  let L := (E n).toLinearMap.comp ((relativeEnvelopingBoundary H n).comp (E (n + 1)).symm.toLinearMap)
  refine ⟨⟨L, L.map_add⟩, ?_⟩
  intro a y
  obtain ⟨z, rfl⟩ := (E (n + 1)).surjective y
  change L (a • E (n + 1) z) = a • L (E (n + 1) z)
  rw [← inducedEquiv_relativeLeftMul H]
  change E n (relativeEnvelopingBoundary H n ((E (n + 1)).symm (E (n + 1) (relativeLeftMul H a (n + 1) z)))) =
    a • E n (relativeEnvelopingBoundary H n ((E (n + 1)).symm (E (n + 1) z)))
  simp only [LinearEquiv.symm_apply_apply]
  have h := LinearMap.congr_fun (relativeLeftMul_boundary H a n) z
  exact (congrArg (E n) h.symm).trans (inducedEquiv_relativeLeftMul H a n _)

@[simp] theorem relativeInductionBoundary_inducedEquiv (n : ℕ)
    (z : RelativeChains envelopingChainAction envBracket H.toSubmodule (n + 1)) :
    relativeInductionBoundary H n (E (n + 1) z) = E n (relativeEnvelopingBoundary H n z) := by
  change E n (relativeEnvelopingBoundary H n ((E (n + 1)).symm (E (n + 1) z))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The induced terms with their enveloping-linear differentials are exact in positive degrees. -/
theorem relativeInductionBoundary_exact [FiniteDimensional ℂ g] (n : ℕ) :
    Function.Exact (relativeInductionBoundary H (n + 1)) (relativeInductionBoundary H n) := by
  let d (j : ℕ) := (relativeInductionBoundary H j).restrictScalars ℂ
  exact (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (relativeEnvelopingBoundary H (n + 1)) (relativeEnvelopingBoundary H n) (d (n + 1)) (d n)
    (E (n + 2)).toLinearMap (E (n + 1)).toLinearMap (E n).toLinearMap
    (LinearMap.ext (relativeInductionBoundary_inducedEquiv H (n + 1)))
    (LinearMap.ext (relativeInductionBoundary_inducedEquiv H n))
    (E (n + 2)).surjective (E (n + 1)).bijective (E n).injective).mp
    (relativeEnveloping_exact_of_finiteDimensional H n)

/-- The augmentation on the induced degree-zero term. -/
def relativeInductionAugmentation : Ind 0 →ₗ[ℂ] ℂ :=
  (relativeEnvelopingAugmentation H).comp (E 0).symm.toLinearMap

theorem relativeInductionAugmentation_surjective :
    Function.Surjective (relativeInductionAugmentation H) :=
  (relativeEnvelopingAugmentation_surjective H).comp (E 0).symm.surjective

/-- The augmentation of the induced complex is exact at the degree-zero term. -/
theorem relativeInduction_exact_zero :
    Function.Exact (relativeInductionBoundary H 0) (relativeInductionAugmentation H) := by
  let d := (relativeInductionBoundary H 0).restrictScalars ℂ
  have hε : (relativeInductionAugmentation H).comp (E 0).toLinearMap =
      LinearMap.id.comp (relativeEnvelopingAugmentation H) := by
    apply LinearMap.ext
    intro z
    change relativeEnvelopingAugmentation H ((E 0).symm (E 0 z)) = relativeEnvelopingAugmentation H z
    rw [LinearEquiv.symm_apply_apply]
  exact (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (relativeEnvelopingBoundary H 0) (relativeEnvelopingAugmentation H) d (relativeInductionAugmentation H)
    (E 1).toLinearMap (E 0).toLinearMap LinearMap.id (LinearMap.ext (relativeInductionBoundary_inducedEquiv H 0))
    hε (E 1).surjective (E 0).bijective Function.injective_id).mp (relativeEnveloping_exact_zero H)

end ClassicalFPP.LieCochain
