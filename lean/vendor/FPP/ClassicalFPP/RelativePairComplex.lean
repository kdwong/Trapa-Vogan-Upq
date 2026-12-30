import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.RelativeEnvelopingInduction
import ClassicalFPP.RationalRelativeChain
import ClassicalFPP.PairComplex
import ClassicalFPP.LieCochainNaturality
import Mathlib.Algebra.Module.ULift
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section

open scoped TensorProduct
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B : Type*} {g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "iU" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "CU" => EnvelopingCoaction.comodule P.adjoint hP
local notation "Cq" => quotientAdjointComodule H P Q hi hB
private abbrev envBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap

private def pointEnvelopingAlgebra (p : B →ₐ[ℂ] ℂ) : U →ₐ[ℂ] U :=
  (Algebra.TensorProduct.rid ℂ ℂ U).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ U) p).comp (EnvelopingCoaction.algebraMap P.adjoint hP))

omit [FiniteDimensional ℂ g] in
private theorem pointEnvelopingAlgebra_apply (p : B →ₐ[ℂ] ℂ) (u : U) :
    pointEnvelopingAlgebra P hP p u = atPoint p CU u := by
  let E := (Algebra.TensorProduct.rid ℂ ℂ U).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℂ U) p)
  have he : E.toLinearMap = LinearMap.tensorComponent p.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    change (Algebra.TensorProduct.rid ℂ ℂ U) (a ⊗ₜ[ℂ] p b) = _
    rw [Algebra.TensorProduct.rid_tmul, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply]
  exact LinearMap.congr_fun he (EnvelopingCoaction.algebraMap P.adjoint hP u)

include hP in
private theorem point_preserves_bracket (p : B →ₐ[ℂ] ℂ) (x y : g) :
    atPoint p P.adjoint (envBracket x y) = envBracket (atPoint p P.adjoint x) (atPoint p P.adjoint y) := by
  change atPoint p P.adjoint ⁅x, y⁆ = ⁅atPoint p P.adjoint x, atPoint p P.adjoint y⁆
  simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p P.adjoint hP).map_lie x y

omit [FiniteDimensional ℂ g] in
include hP in
private theorem point_enveloping_generator (p : B →ₐ[ℂ] ℂ) (x : g) :
    atPoint p CU (iU x) = iU (atPoint p P.adjoint x) := by
  let _ := P.adjoint
  let _ := CU
  let f := EnvelopingCoaction.generatorHom P.adjoint hP
  exact atPoint_natural p f.toLinearMap f.map_coact x

omit [FiniteDimensional ℂ g] in
include hP in
private theorem point_preserves_enveloping_action (p : B →ₐ[ℂ] ℂ) (x : g) (u : U) :
    atPoint p CU (envelopingChainAction x u) =
      envelopingChainAction (atPoint p P.adjoint x) (atPoint p CU u) := by
  simp only [envelopingChainAction_apply, ← pointEnvelopingAlgebra_apply, map_neg, map_mul]
  rw [pointEnvelopingAlgebra_apply P hP p (iU x), point_enveloping_generator P hP]

include hP in
/-- The bracket is equivariant for the actual evaluated adjoint coaction. -/
theorem relativeEnvelopingChainBracket_atPoint (p : B →ₐ[ℂ] ℂ) (x y : g) :
    atPoint p P.adjoint ⁅x, y⁆ = ⁅atPoint p P.adjoint x, atPoint p P.adjoint y⁆ :=
  point_preserves_bracket P hP p x y

omit [FiniteDimensional ℂ g] in
/-- Negative right multiplication is equivariant for the actual rational
enveloping coaction. -/
theorem relativeEnvelopingChainAction_atPoint (p : B →ₐ[ℂ] ℂ) (x : g) (u : U) :
    atPoint p (CU) (envelopingChainAction x u) =
      envelopingChainAction (atPoint p P.adjoint x) (atPoint p (CU) u) :=
  point_preserves_enveloping_action P hP p x u

local notation "Rel" => RelativeChains envelopingChainAction envBracket H.toSubmodule
local notation "δrel" => rationalRelativeChainComodule P.adjoint CU envelopingChainAction envBracket
  H.toSubmodule hB (point_preserves_bracket P hP) (point_preserves_enveloping_action P hP)
  (atPoint_subpair_stable H P Q hi)

/-- The established rational coaction on relative enveloping chains,
before compact coinvariants are taken. -/
abbrev relativeEnvelopingChainCoaction (n : ℕ) :
    TauCeti.Comodule ℂ B
      (RelativeChains envelopingChainAction (LieAlgebra.ad ℂ g).toLinearMap H.toSubmodule n) :=
  δrel n
local instance relativePairExteriorChainAddGroup (n : ℕ) : AddCommGroup (Chains g U n) :=
  TensorProduct.addCommGroup
private abbrev qChain (n : ℕ) : Chains g U n →ₗ[ℂ] Rel n :=
  (relativeChainRelations envelopingChainAction envBracket H.toSubmodule n).mkQ
private abbrev relBoundary (n : ℕ) :=
  relativeBoundary envelopingChainAction envBracket H.toSubmodule
    (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z) n

local notation "E" => relativeEnvelopingInducedEquiv H
local notation "Z" => relativeExteriorGKModule H P Q hP hi hB hinc hder

/-- The standard relative term with its compatible algebraic pair actions. -/
abbrev relativeInducedPair (n : ℕ) : Representations P :=
  RationalInduction.pairModule H P Q (Z n) hP hi hinc hder

local notation "X" => relativeInducedPair H P Q hP hi hB hinc hder

local notation "Cind" => fun n ↦ RationalInduction.pairCoaction H P Q (Z n) hP hi

theorem relativeInducedPair_coaction (n : ℕ) : (X n).coaction = Cind n :=
  (inferInstance : P.Presentation).action_injective
    (Representations.action_coaction (X n))

theorem relativeExterior_coaction (n : ℕ) :
    (Z n).coaction = exteriorPowerComodule Cq n :=
  (inferInstance : Q.Presentation).action_injective
    (Representations.action_coaction (Z n))

private theorem induced_atPoint_mkQ (p : B →ₐ[ℂ] ℂ) (n : ℕ) (u : U) (w : (Z n).V) :
    let r := ((compactLieInductionRelations H (Z n).action).mkQ.restrictScalars ℂ)
    atPoint p (Cind n) (r (u ⊗ₜ[ℂ] w)) =
      r (atPoint p CU u ⊗ₜ[ℂ] atPoint p (Z n).coaction w) := by
  let _ := CU
  let _ := (Z n).coaction
  let _ := tensor ℂ B U (Z n).V
  let _ := Cind n
  let r := RationalInduction.quotientHom H (Z n).action P.adjoint hP Q.adjoint
    (Z n).coaction hi (RationalInduction.inducing_covariance H Q (Z n))
  have he := atPoint_natural p r.toLinearMap r.map_coact (u ⊗ₜ[ℂ] w)
  rw [atPoint_tensor p CU (Z n).coaction] at he
  exact he

/-- The linear equivalence between the two presentations of the relative terms is colinear. -/
theorem relativeEnvelopingInducedEquiv_colinear (n : ℕ) :
    ((E n).toLinearMap.rTensor B).comp (δrel n).coact = (Cind n).coact.comp (E n).toLinearMap := by
  apply colinear_of_algebraicPoints hB
  intro p z
  let A := atPoint p (δrel n)
  let C := atPoint p (Cind n)
  let L := (E n).toLinearMap.comp (A.comp (qChain H n))
  let R := C.comp ((E n).toLinearMap.comp (qChain H n))
  have h : L = R := by
    apply chainMap_ext
    intro v u
    let t := exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u
    change E n (atPoint p (δrel n) (qChain H n t)) = atPoint p (Cind n) (E n (qChain H n t))
    rw [atPoint_rationalRelativeChainComodule]
    simp only [qChain, mapRelativeChains_mkQ, t, exteriorChainMap_apply]
    change E n (qChain H n (exteriorPower.ιMulti ℂ n (fun j ↦ atPoint p P.adjoint (v j)) ⊗ₜ[ℂ]
      atPoint p CU u)) = atPoint p (Cind n) (E n (qChain H n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u)))
    rw [relativeEnvelopingInducedEquiv_mkQ, relativeEnvelopingInducedEquiv_mkQ]
    let proj := (compactLieInductionRelations H (Z n).action).mkQ.restrictScalars ℂ
    let q := H.toSubmodule.mkQ
    let w := exteriorPower.map n q (exteriorPower.ιMulti ℂ n v)
    change proj (atPoint p CU u ⊗ₜ[ℂ] exteriorPower.map n q
      (exteriorPower.ιMulti ℂ n (fun j ↦ atPoint p P.adjoint (v j)))) =
        atPoint p (Cind n) (proj (u ⊗ₜ[ℂ] w))
    have e := induced_atPoint_mkQ H P Q hP hi hB hinc hder p n u w
    rw [relativeExterior_coaction] at e
    change atPoint p (Cind n) (proj (u ⊗ₜ[ℂ] w)) =
      proj (atPoint p CU u ⊗ₜ[ℂ] atPoint p (exteriorPowerComodule Cq n) w) at e
    rw [e]
    simp only [w, q, exteriorPower_atPoint, exteriorPower.map_apply_ιMulti]
    have hq : (fun j ↦ H.toSubmodule.mkQ (atPoint p P.adjoint (v j))) =
        fun j ↦ atPoint p Cq (H.toSubmodule.mkQ (v j)) :=
      funext fun j ↦ (atPoint_quotientAdjoint H P Q hi hB p (v j)).symm
    exact congrArg (fun t ↦ proj (atPoint p CU u ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ n t)) hq
  obtain ⟨t, rfl⟩ := (relativeChainRelations envelopingChainAction envBracket H.toSubmodule n).mkQ_surjective z
  exact LinearMap.congr_fun h t

private abbrev inducedD (n : ℕ) := (relativeInductionBoundary H n).restrictScalars ℂ

private theorem relativeInducedBoundary_colinear (n : ℕ) :
    ((inducedD H n).rTensor B).comp (Cind (n + 1)).coact = (Cind n).coact.comp (inducedD H n) := by
  apply colinear_of_algebraicPoints hB
  intro p y
  obtain ⟨z, rfl⟩ := (E (n + 1)).surjective y
  have hin := atPoint_natural p (E (n + 1)).toLinearMap
    (relativeEnvelopingInducedEquiv_colinear H P Q hP hi hB hinc hder (n + 1)) z
  have hout := atPoint_natural p (E n).toLinearMap
    (relativeEnvelopingInducedEquiv_colinear H P Q hP hi hB hinc hder n) (relBoundary H n z)
  have hδ := atPoint_natural p (relBoundary H n)
    (relativeBoundary_colinear P.adjoint CU envelopingChainAction envBracket H.toSubmodule hB
      (point_preserves_bracket P hP) (point_preserves_enveloping_action P hP) (atPoint_subpair_stable H P Q hi)
      (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z) n) z
  change inducedD H n (atPoint p (Cind (n + 1)) (E (n + 1) z)) =
    atPoint p (Cind n) (inducedD H n (E (n + 1) z))
  let b : compactLieInducedModule H (relativeExteriorAction H n) →ₗ[ℂ]
      compactLieInducedModule H (relativeExteriorAction H n) := atPoint p (Cind n)
  refine (congrArg (inducedD H n) hin).trans ?_
  refine (relativeInductionBoundary_inducedEquiv H n _).trans ?_
  refine (congrArg (E n) hδ.symm).trans ?_
  exact hout.symm.trans (congrArg b (relativeInductionBoundary_inducedEquiv H n z).symm)

/-- The standard relative differential is a morphism of algebraic joint modules. -/
def relativePairBoundary (n : ℕ) : X (n + 1) ⟶ X n :=
  Representations.ofMap (inducedD H n) (by
    refine ⟨?_, ?_⟩
    · intro x v
      exact (relativeInductionBoundary H n).map_smul (iU x) v
    · have h := (relativeInducedBoundary_colinear H P Q hP hi hB hinc hder n).symm
      unfold Representations.coact
      rw [relativeInducedPair_coaction, relativeInducedPair_coaction]
      exact h)

private theorem relativePairBoundary_square_zero (n : ℕ) :
    relativePairBoundary H P Q hP hi hB hinc hder (n + 1) ≫
      relativePairBoundary H P Q hP hi hB hinc hder n = 0 := by
  apply Representations.hom_ext
  have h : Function.Exact (inducedD H (n + 1)) (inducedD H n) := relativeInductionBoundary_exact H n
  exact h.linearMap_comp_eq_zero

/-- The standard relative complex in the category of algebraic joint modules. -/
def relativePairComplex : ChainComplex (Representations P) ℕ :=
  ChainComplex.of X (relativePairBoundary H P Q hP hi hB hinc hder)
    (relativePairBoundary_square_zero H P Q hP hi hB hinc hder)

/-- The standard relative pair complex is exact in positive degrees. -/
theorem relativePairComplex_exactAt_succ (n : ℕ) :
    (relativePairComplex H P Q hP hi hB hinc hder).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  apply Representations.shortComplex_exact_of_range
  have h : Function.Exact (inducedD H (n + 1)) (inducedD H n) := relativeInductionBoundary_exact H n
  let K := relativePairComplex H P Q hP hi hB hinc hder
  let d := relativePairBoundary H P Q hP hi hB hinc hder
  have hd₁ : K.d (n + 2) (n + 1) = d (n + 1) := ChainComplex.of_d X d (n + 1)
  have hd₀ : K.d (n + 1) n = d n := ChainComplex.of_d X d n
  change LinearMap.range (Representations.linearMap (K.d (n + 2) (n + 1))) =
    LinearMap.ker (Representations.linearMap (K.d (n + 1) n))
  rw [hd₁, hd₀]
  exact h.linearMap_ker_eq.symm

omit [FiniteDimensional ℂ g] in
private theorem inducedEquiv_smul_mk (n : ℕ) (z : ⋀[ℂ]^n g) (a u : U) :
    a • E n (qChain H n (z ⊗ₜ[ℂ] u)) = E n (qChain H n (z ⊗ₜ[ℂ] (a * u))) := by
  rw [relativeEnvelopingInducedEquiv_mkQ, relativeEnvelopingInducedEquiv_mkQ]
  let N := compactLieInductionRelations H (relativeExteriorAction H n)
  let w := exteriorPower.map n H.toSubmodule.mkQ z
  change a • N.mkQ (u ⊗ₜ[ℂ] w) = N.mkQ ((a * u) ⊗ₜ[ℂ] w)
  rw [← N.mkQ.map_smul, TensorProduct.smul_tmul', smul_eq_mul]

section Coefficients

variable {Y : Representations.{u} P}

private abbrev relativePairChainMap {n : ℕ} (F : X n ⟶ Y) : Chains g U n →ₗ[ℂ] Y.V :=
  (Representations.linearMap F).comp ((E n).toLinearMap.comp (qChain H n))

local notation "L" => relativePairChainMap H P Q hP hi hB hinc hder
local notation "ev₁" => LinearMap.applyₗ (R := ℂ) (1 : U)

/-- Evaluation of a morphism on exterior generators defines an alternating cochain
with coefficients in the target module. -/
def relativePairCochain {n : ℕ} (F : X n ⟶ Y) : Cochain g Y.V n :=
  (ev₁).compAlternatingMap (cochainOfMap (L F))

@[simp] theorem relativePairCochain_apply {n : ℕ} (F : X n ⟶ Y) (v : Fin n → g) :
    relativePairCochain H P Q hP hi hB hinc hder F v =
      Representations.linearMap F (compactLieInducedGenerator H (Z n).action
        (exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (v i)))) := by
  change Representations.linearMap F (E n (qChain H n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] (1 : U)))) = _
  rw [relativeEnvelopingInducedEquiv_mkQ, exteriorPower.map_apply_ιMulti]
  rfl

/-- Precomposition with the relative boundary gives the Chevalley–Eilenberg differential
with the original coefficient action on the target module. -/
theorem relativePairCochain_boundary {n : ℕ} (F : X n ⟶ Y) :
    relativePairCochain H P Q hP hi hB hinc hder
      (relativePairBoundary H P Q hP hi hB hinc hder n ≫ F) =
      differential Y.action.toLinearMap envBracket n (relativePairCochain H P Q hP hi hB hinc hder F) := by
  have hL : L (relativePairBoundary H P Q hP hi hB hinc hder n ≫ F) =
      (L F).comp (boundary envelopingChainAction envBracket n) := by
    apply LinearMap.ext
    intro t
    change Representations.linearMap F (inducedD H n (E (n + 1) (qChain H (n + 1) t))) =
      Representations.linearMap F (E n (qChain H n (boundary envelopingChainAction envBracket n t)))
    exact congrArg (Representations.linearMap F)
      (relativeInductionBoundary_inducedEquiv H n (qChain H (n + 1) t))
  simp only [relativePairCochain, hL]
  rw [cochainOfMap_boundary envelopingChainAction envBracket (fun x y ↦ (lie_skew y x).symm)]
  have h := differential_natural_on Y.action.toLinearMap envBracket
    (dualCoefficientAction envelopingChainAction) envBracket
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm)
    LinearMap.id ev₁ (fun _ _ ↦ rfl) (cochainOfMap (L F)) (by
      intro x v
      change dualCoefficientAction envelopingChainAction x (cochainOfMap (L F) v) (1 : U) =
        Y.action x (cochainOfMap (L F) v (1 : U))
      simp only [dualCoefficientAction_apply, envelopingChainAction_apply, one_mul, map_neg, neg_neg,
        cochainOfMap_apply]
      let w := exteriorPower.ιMulti ℂ n v
      have hw := inducedEquiv_smul_mk H n w (iU x) (1 : U)
      rw [mul_one] at hw
      change Representations.linearMap F (E n (qChain H n (w ⊗ₜ[ℂ] iU x))) =
        Y.action x (Representations.linearMap F (E n (qChain H n (w ⊗ₜ[ℂ] (1 : U)))))
      rw [← hw]
      exact (Representations.morphism_intertwines F).1 x _)
  simpa only [AlternatingMap.compLinearMap_id] using h

end Coefficients

section Augmentation

/-- The trivial one-dimensional module for an algebraic pair. -/
abbrev relativePairTrivial : Representations.{u} P :=
  Representations.ofCoefficients (ModuleCat.of ℂ (ULift.{u} ℂ)) (0)
    (TauCeti.Comodule.trivial) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      apply LinearMap.ext
      intro z
      change 0 = LinearMap.tensorComponent (tangentFunctional B D) (z ⊗ₜ[ℂ] (1 : B))
      have h : tangentFunctional B D 1 = 0 := by
        change Coalgebra.counit (D.val 1) = 0
        simp
      rw [LinearMap.tensorComponent_tmul, h, zero_smul]
    · refine ⟨0, ?_⟩
      apply TensorProduct.ext'
      intro x z
      rfl

local notation "εI" => relativeInductionAugmentation H
local notation "ε" => envelopingAugmentation (g := g)

private abbrev scalarLift : ℂ ≃ₗ[ℂ] ULift.{u} ℂ := ULift.moduleEquiv.symm

private abbrev augLift := (scalarLift).toLinearMap.comp (εI)

omit [FiniteDimensional ℂ g] in
private theorem inducedAugmentation_mk (v : Fin 0 → g) (u : U) :
    εI (E 0 (qChain H 0 (exteriorPower.ιMulti ℂ 0 v ⊗ₜ[ℂ] u))) = ε u := by
  simp only [relativeInductionAugmentation, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, qChain, relativeEnvelopingAugmentation_mkQ, envelopingZeroChainEquiv_apply]

omit [FiniteDimensional ℂ g] in
include hP in
private theorem envelopingAugmentation_atPoint (p : B →ₐ[ℂ] ℂ) (u : U) :
    ε (atPoint p CU u) = ε u := by
  have he : (ε).comp (pointEnvelopingAlgebra P hP p) = ε := by
    apply EnvelopingCoaction.algHom_ext_ι
    intro x
    change ε (pointEnvelopingAlgebra P hP p (iU x)) = ε (iU x)
    rw [pointEnvelopingAlgebra_apply, point_enveloping_generator P hP, envelopingAugmentation_ι,
      envelopingAugmentation_ι]
  exact (congrArg ε (pointEnvelopingAlgebra_apply P hP p u).symm).trans (DFunLike.congr_fun he u)

/-- The augmentation to the trivial module intertwines both pair actions. -/
def relativePairAugmentation : X 0 ⟶ relativePairTrivial P :=
  Representations.ofMap (augLift H) (by
    refine ⟨?_, ?_⟩
    · intro x y
      obtain ⟨z, rfl⟩ := (E 0).surjective y
      let F := (εI).comp ((X 0).action x)
      have he : F.comp ((E 0).toLinearMap.comp (qChain H 0)) = 0 := by
        apply chainMap_ext
        intro v a
        change εI (iU x • E 0 (qChain H 0 (exteriorPower.ιMulti ℂ 0 v ⊗ₜ[ℂ] a))) = 0
        rw [inducedEquiv_smul_mk, inducedAugmentation_mk, map_mul, envelopingAugmentation_ι, zero_mul]
      obtain ⟨t, rfl⟩ := (relativeChainRelations envelopingChainAction envBracket H.toSubmodule 0).mkQ_surjective z
      change scalarLift ((F.comp ((E 0).toLinearMap.comp (qChain H 0))) t) = 0
      rw [LinearMap.congr_fun he t, LinearMap.zero_apply, map_zero]
    · symm
      apply colinear_of_algebraicPoints hB
      intro p y
      obtain ⟨z, rfl⟩ := (E 0).surjective y
      have hin := atPoint_natural p (E 0).toLinearMap
        (relativeEnvelopingInducedEquiv_colinear H P Q hP hi hB hinc hder 0) z
      have htriv (r : ULift.{u} ℂ) : atPoint p (relativePairTrivial P).coaction r = r := by
        unfold relativePairTrivial
        rw [Representations.coaction_ofCoefficients]
        change LinearMap.tensorComponent p.toLinearMap (r ⊗ₜ[ℂ] (1 : B)) = r
        rw [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
      rw [relativeInducedPair_coaction]
      change scalarLift (εI (atPoint p (Cind 0) (E 0 z))) =
        atPoint p (relativePairTrivial P).coaction (scalarLift (εI (E 0 z)))
      rw [htriv]
      apply congrArg scalarLift
      refine (congrArg εI hin).trans ?_
      let L := (εI).comp ((E 0).toLinearMap.comp ((atPoint p (δrel 0)).comp (qChain H 0)))
      let R := (εI).comp ((E 0).toLinearMap.comp (qChain H 0))
      have h : L = R := by
        apply chainMap_ext
        intro v u
        change εI (E 0 (atPoint p (δrel 0) (qChain H 0 (exteriorPower.ιMulti ℂ 0 v ⊗ₜ[ℂ] u)))) =
          εI (E 0 (qChain H 0 (exteriorPower.ιMulti ℂ 0 v ⊗ₜ[ℂ] u)))
        rw [atPoint_rationalRelativeChainComodule]
        simp only [qChain, mapRelativeChains_mkQ, exteriorChainMap_apply]
        exact (inducedAugmentation_mk H _ _).trans
          ((envelopingAugmentation_atPoint P hP p u).trans (inducedAugmentation_mk H v u).symm)
      obtain ⟨t, rfl⟩ := (relativeChainRelations envelopingChainAction envBracket H.toSubmodule 0).mkQ_surjective z
      exact LinearMap.congr_fun h t)

/-- The augmentation is an epimorphism in the category of algebraic pairs. -/
theorem relativePairAugmentation_epi :
    Epi (relativePairAugmentation H P Q hP hi hB hinc hder) :=
  Representations.epi_of_surjective _ (scalarLift.surjective.comp (relativeInductionAugmentation_surjective H))

omit [FiniteDimensional ℂ g] in
private theorem augLift_exact : Function.Exact (inducedD H 0) (augLift H) := by
  intro x
  have h : Function.Exact (inducedD H 0) εI := relativeInduction_exact_zero H
  change scalarLift (εI x) = 0 ↔ _
  have he : scalarLift (εI x) = 0 ↔ εI x = 0 := by
    rw [← scalarLift.map_zero]
    exact scalarLift.injective.eq_iff
  exact he.trans (h x)

/-- The augmentation annihilates the degree-one boundary. -/
theorem relativePairAugmentation_zero :
    relativePairBoundary H P Q hP hi hB hinc hder 0 ≫ relativePairAugmentation H P Q hP hi hB hinc hder = 0 := by
  apply Representations.hom_ext
  exact (augLift_exact H).linearMap_comp_eq_zero

/-- The augmented relative complex is exact at its degree-zero term in the pair category. -/
theorem relativePairAugmentation_exact :
    (ShortComplex.mk _ _ (relativePairAugmentation_zero H P Q hP hi hB hinc hder)).Exact := by
  apply Representations.shortComplex_exact_of_range
  exact (augLift_exact H).linearMap_ker_eq.symm

end Augmentation

end ClassicalFPP.LieCochain
