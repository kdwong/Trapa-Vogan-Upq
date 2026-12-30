import ClassicalFPP.RelativeLieChainNaturality
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ιg" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
private abbrev chainLieBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
local notation "bracket" => chainLieBracket (g := g)

local instance envelopingChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains g U n) :=
  TensorProduct.addCommGroup

/-- Negative right multiplication gives the coefficient action on enveloping chains. -/
def envelopingChainAction : g →ₗ[ℂ] Module.End ℂ U :=
  -((LinearMap.mul ℂ U).flip.comp (ιg).toLinearMap)

@[simp] theorem envelopingChainAction_apply (x : g) (a : U) :
    envelopingChainAction x a = -(a * ιg x) := rfl

theorem envelopingChainAction_compatible (x y : g) (a : U) :
    envelopingChainAction x (envelopingChainAction y a) =
      envelopingChainAction ⁅x, y⁆ a + envelopingChainAction y (envelopingChainAction x a) := by
  simp only [envelopingChainAction_apply, neg_mul, neg_neg, LieHom.map_lie, Ring.lie_def,
    mul_sub, mul_assoc]
  abel

theorem leftMultiplication_intertwines_envelopingChainAction (a : U) (x : g) (v : U) :
    a * envelopingChainAction x v = envelopingChainAction x (a * v) := by
  rw [envelopingChainAction_apply, envelopingChainAction_apply, mul_neg, mul_assoc]

/-- The relative Chevalley–Eilenberg chains with enveloping algebra coefficients. -/
def envelopingRelativeChainComplex (H : LieSubalgebra ℂ g) : ChainComplex (ModuleCat ℂ) ℕ :=
  relativeChainComplex envelopingChainAction bracket H.toSubmodule
    (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z)

/-- The algebra map to the scalars induced by the zero Lie algebra map. -/
def envelopingAugmentation : U →ₐ[ℂ] ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ (0 : g →ₗ⁅ℂ⁆ ℂ)

@[simp] theorem envelopingAugmentation_ι (x : g) :
    envelopingAugmentation (ιg x) = 0 :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x

/-- The zero-degree exterior chain space canonically identifies with its coefficients. -/
def envelopingZeroChainEquiv : Chains g U 0 ≃ₗ[ℂ] U :=
  (TensorProduct.congr (exteriorPower.zeroEquiv ℂ g) (LinearEquiv.refl ℂ U)).trans
    (TensorProduct.lid ℂ U)

@[simp] theorem envelopingZeroChainEquiv_apply (v : Fin 0 → g) (a : U) :
    envelopingZeroChainEquiv (exteriorPower.ιMulti ℂ 0 v ⊗ₜ[ℂ] a) = a := by
  simp only [envelopingZeroChainEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    exteriorPower.zeroEquiv_ιMulti, LinearEquiv.refl_apply, TensorProduct.lid_tmul, one_smul]

/-- In degree one the enveloping boundary multiplies by the Lie generator on the right. -/
theorem envelopingBoundary_one (v : Fin 1 → g) (a : U) :
    envelopingZeroChainEquiv
      (boundary envelopingChainAction bracket 0 (exteriorPower.ιMulti ℂ 1 v ⊗ₜ[ℂ] a)) =
        a * ιg (v 0) := by
  rw [boundary_apply]
  change envelopingZeroChainEquiv
    (actionDifferential (dualCoefficientAction envelopingChainAction) (universalCochain 0) v a) = _
  rw [actionDifferential_apply, LinearMap.sum_apply]
  let s (i : Fin 1) := ((-1 : ℤ) ^ (i : ℕ) •
    dualCoefficientAction envelopingChainAction (v i) (universalCochain 0 (i.removeNth v))) a
  change envelopingZeroChainEquiv (∑ i, s i) = _
  rw [Fin.sum_univ_one]
  simp only [s, Fin.val_zero, pow_zero, one_smul, dualCoefficientAction_apply, cochainOfMap_apply,
    LinearMap.id_apply, envelopingChainAction_apply, TensorProduct.tmul_neg, neg_neg,
    envelopingZeroChainEquiv_apply]

/-- Augmentation kills the image of the degree-one enveloping boundary. -/
theorem envelopingAugmentation_boundary :
    (envelopingAugmentation.toLinearMap.comp envelopingZeroChainEquiv.toLinearMap).comp
      (boundary envelopingChainAction bracket 0) = 0 := by
  apply chainMap_ext
  intro v a
  change envelopingAugmentation (envelopingZeroChainEquiv
    (boundary envelopingChainAction bracket 0 (exteriorPower.ιMulti ℂ 1 v ⊗ₜ[ℂ] a))) = 0
  rw [envelopingBoundary_one, map_mul, envelopingAugmentation_ι, mul_zero]

private abbrev degreeOneDifferential : Chains g U 1 →ₗ[ℂ] U :=
  envelopingZeroChainEquiv.toLinearMap.comp (boundary envelopingChainAction bracket 0)

private theorem mul_mem_envelopingBoundaryImage (a : U) {v : U}
    (hv : v ∈ LinearMap.range (degreeOneDifferential (g := g))) :
    a * v ∈ LinearMap.range (degreeOneDifferential (g := g)) := by
  obtain ⟨x, rfl⟩ := hv
  let L := LinearMap.mulLeft ℂ a
  have he : L.comp degreeOneDifferential =
      degreeOneDifferential.comp (exteriorChainMap (LinearMap.id : g →ₗ[ℂ] g) L 1) := by
    apply chainMap_ext
    intro v u
    change a * envelopingZeroChainEquiv
      (boundary envelopingChainAction bracket 0 (exteriorPower.ιMulti ℂ 1 v ⊗ₜ[ℂ] u)) = _
    simp only [degreeOneDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
      exteriorChainMap_apply, LinearMap.id_apply, envelopingBoundary_one]
    exact (mul_assoc _ _ _).symm
  exact ⟨_, (LinearMap.congr_fun he x).symm⟩

/-- At degree zero the absolute enveloping chains are exact after augmentation. -/
theorem envelopingBoundaryImage_eq_ker :
    LinearMap.range (degreeOneDifferential (g := g)) =
      LinearMap.ker (envelopingAugmentation (g := g)).toLinearMap := by
  let ε := envelopingAugmentation (g := g)
  let R := LinearMap.range (degreeOneDifferential (g := g))
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff]
    exact envelopingAugmentation_boundary
  · have h (a : U) : a - ε a • (1 : U) ∈ R := by
      induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι ℂ g with
      | ι x =>
        simp only [ε, envelopingAugmentation_ι, zero_smul, sub_zero]
        refine ⟨exteriorPower.ιMulti ℂ 1 (fun _ ↦ x) ⊗ₜ[ℂ] (1 : U), ?_⟩
        change envelopingZeroChainEquiv (boundary envelopingChainAction bracket 0
          (exteriorPower.ιMulti ℂ 1 (fun _ ↦ x) ⊗ₜ[ℂ] (1 : U))) = _
        rw [envelopingBoundary_one, one_mul]
      | algebraMap z =>
        have e : ε (algebraMap ℂ U z) = z := ε.commutes z
        rw [e, Algebra.algebraMap_eq_smul_one, sub_self]
        exact R.zero_mem
      | add a b ha hb =>
        rw [map_add, add_smul, add_sub_add_comm]
        exact R.add_mem ha hb
      | mul a b ha hb =>
        have he : a * b - ε (a * b) • (1 : U) =
            a * (b - ε b • 1) + ε b • (a - ε a • 1) := by
          simp only [map_mul, mul_sub, Algebra.mul_smul_comm, mul_one, smul_sub, smul_smul]
          rw [mul_comm (ε b) (ε a)]
          abel
        rw [he]
        exact R.add_mem (mul_mem_envelopingBoundaryImage a hb) (R.smul_mem (ε b) ha)
    intro a ha
    have hz : ε a = 0 := LinearMap.mem_ker.mp ha
    simpa only [hz, zero_smul, sub_zero] using h a

variable (H : LieSubalgebra ℂ g)

local notation "R₀" => relativeChainRelations envelopingChainAction bracket H.toSubmodule 0
private abbrev relativeEnvelopingBoundaryZero :=
  relativeBoundary envelopingChainAction bracket H.toSubmodule
    (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z) 0

local notation "d₀" => relativeEnvelopingBoundaryZero H

private theorem relativeEnvelopingRelations_le_ker :
    R₀ ≤ LinearMap.ker (envelopingAugmentation.toLinearMap.comp envelopingZeroChainEquiv.toLinearMap) := by
  rw [relativeChainRelations, sup_le_iff]
  refine ⟨?_, bot_le⟩
  rw [iSup_le_iff]
  intro x
  rw [LinearMap.range_le_ker_iff]
  apply chainMap_ext
  intro v u
  simp only [LinearMap.comp_apply, diagonalChainAction, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, exteriorAction_apply, Finset.univ_eq_empty,
    Finset.sum_empty, TensorProduct.zero_tmul, zero_add, envelopingChainAction_apply,
    LinearEquiv.coe_coe, envelopingZeroChainEquiv_apply, AlgHom.toLinearMap_apply,
    map_neg, map_mul, envelopingAugmentation_ι, mul_zero, neg_zero, LinearMap.zero_apply]

/-- The standard relative enveloping chains carry the augmentation to the trivial module. -/
def relativeEnvelopingAugmentation :
    RelativeChains envelopingChainAction bracket H.toSubmodule 0 →ₗ[ℂ] ℂ :=
  (R₀).liftQ (envelopingAugmentation.toLinearMap.comp envelopingZeroChainEquiv.toLinearMap)
    (relativeEnvelopingRelations_le_ker H)

@[simp] theorem relativeEnvelopingAugmentation_mkQ (x : Chains g U 0) :
    relativeEnvelopingAugmentation H ((R₀).mkQ x) = envelopingAugmentation (envelopingZeroChainEquiv x) := rfl

theorem relativeEnvelopingAugmentation_surjective :
    Function.Surjective (relativeEnvelopingAugmentation H) := by
  intro z
  refine ⟨(R₀).mkQ (envelopingZeroChainEquiv.symm (algebraMap ℂ U z)), ?_⟩
  rw [relativeEnvelopingAugmentation_mkQ, LinearEquiv.apply_symm_apply]
  exact envelopingAugmentation.commutes z

/-- The augmented relative enveloping complex is exact at its degree-zero term. -/
theorem relativeEnveloping_exact_zero : Function.Exact d₀ (relativeEnvelopingAugmentation H) := by
  rw [LinearMap.exact_iff, eq_comm]
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff]
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (relativeChainRelations envelopingChainAction bracket H.toSubmodule 1).mkQ_surjective x
    change envelopingAugmentation (envelopingZeroChainEquiv (boundary envelopingChainAction bracket 0 v)) = 0
    exact LinearMap.congr_fun envelopingAugmentation_boundary v
  · intro x hx
    obtain ⟨v, rfl⟩ := (R₀).mkQ_surjective x
    have hv : envelopingZeroChainEquiv v ∈ LinearMap.ker envelopingAugmentation.toLinearMap :=
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)
    obtain ⟨w, hw⟩ := envelopingBoundaryImage_eq_ker.ge hv
    have h : boundary envelopingChainAction bracket 0 w = v :=
      envelopingZeroChainEquiv.injective hw
    refine ⟨(relativeChainRelations envelopingChainAction bracket H.toSubmodule 1).mkQ w, ?_⟩
    change (R₀).mkQ (boundary envelopingChainAction bracket 0 w) = (R₀).mkQ v
    exact congrArg (R₀).mkQ h

end ClassicalFPP.LieCochain
