import ClassicalFPP.CohomologicalCompactAdjointTransport
import ClassicalFPP.RightCohomologicalRelativeMultiplicity
import ClassicalFPP.ZuckermanRelativeTensorProjection

noncomputable section

set_option quotPrecheck false

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

/-- Evaluation after transport by an isomorphism, for a square in the first
variable of the linear Hom functor. -/
private theorem evaluate_precomposition {𝒜 : Type*} [Category.{u} 𝒜]
    [Preadditive 𝒜] [Linear ℂ 𝒜] {S T A V : 𝒜} {M N : ModuleCat.{u} ℂ}
    (b : S ⟶ T) (e : A ≅ V)
    (i : ModuleCat.of ℂ (T ⟶ V) ≅ M) (j : ModuleCat.of ℂ (S ⟶ V) ≅ N)
    (k : M ⟶ N)
    (h : ((linearCoyoneda ℂ 𝒜).map b.op).app V ≫ j.hom = i.hom ≫ k)
    (f : T ⟶ A) :
    ((((linearCoyoneda ℂ 𝒜).obj (Opposite.op S)).mapIso e) ≪≫ j).hom (b ≫ f) =
      k (((((linearCoyoneda ℂ 𝒜).obj (Opposite.op T)).mapIso e) ≪≫ i).hom f) := by
  change j.hom ((b ≫ f) ≫ e.hom) = k (i.hom (f ≫ e.hom))
  refine (congrArg (fun x ↦ j.hom x) (Category.assoc b f e.hom)).trans ?_
  exact congrArg (fun d : ModuleCat.of ℂ (T ⟶ V) ⟶ N ↦ d (f ≫ e.hom)) h

/-- Evaluation of a square in the second variable of the linear Hom
functor. The two vertical comparisons can be computed in any resolution. -/
private theorem evaluate_tensor_square {𝒜 : Type*} [Category.{u} 𝒜]
    [Preadditive 𝒜] [Linear ℂ 𝒜] {S T A V Y : 𝒜} {M N : ModuleCat.{u} ℂ}
    (e : A ≅ V) (a : V ⟶ Y)
    (τ : ModuleCat.of ℂ (T ⟶ Y) ⟶ ModuleCat.of ℂ (S ⟶ V))
    (i : ModuleCat.of ℂ (T ⟶ V) ≅ M) (j : ModuleCat.of ℂ (S ⟶ V) ≅ N)
    (k : M ⟶ N)
    {i₀ : ModuleCat.of ℂ (T ⟶ V) ⟶ M} {j₀ : ModuleCat.of ℂ (S ⟶ V) ⟶ N}
    (hi : i.hom = i₀) (hj : j.hom = j₀)
    (h : ((linearCoyoneda ℂ 𝒜).obj (Opposite.op T)).map a ≫ τ ≫ j₀ = i₀ ≫ k)
    (f : T ⟶ A) (g : S ⟶ A)
    (he : g ≫ e.hom = τ (f ≫ e.hom ≫ a)) :
    ((((linearCoyoneda ℂ 𝒜).obj (Opposite.op S)).mapIso e) ≪≫ j).hom g =
      k (((((linearCoyoneda ℂ 𝒜).obj (Opposite.op T)).mapIso e) ≪≫ i).hom f) := by
  change j.hom (g ≫ e.hom) = k (i.hom (f ≫ e.hom))
  rw [hi, hj, he, ← Category.assoc]
  exact congrArg (fun d : ModuleCat.of ℂ (T ⟶ V) ⟶ N ↦ d (f ≫ e.hom)) h

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "U" => (ResK).obj
  (adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential)
local notation "act" => compactHom_adjointAction (P.compactLiePair_full hC)
  P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
  P.preservesBracket P.adjoint_differential hC
local notation "Co" => LieCochain.relativePairCoefficientCochainFunctor
  (H) (MPair) (HPair) (hM) (hi) hB (hinc) (hder) (hH)
local notation "CoH" n => (Co) ⋙
  HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n

local instance rightCompactAdjointFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] g₀))

local instance rightCompactRestrictedFinite (T : Representations.{u} (KPair))
    [FiniteDimensional ℂ T.V] : FiniteDimensional ℂ (restrictCompact (r) T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance rightCompactRestrictedFunctorFinite (T : Representations.{u} (KPair))
    [FiniteDimensional ℂ T.V] : FiniteDimensional ℂ ((restrictCompactFunctor (r)).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance rightCompactAdjointProductFinite (T D : Representations.{u} (KPair))
    [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ D.V] :
    FiniteDimensional ℂ (tensorProduct T D hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] D.V))

local notation "G" T => tensorRight (finiteDualModule hB (restrictCompact (r) T)) hB
local notation "c" => Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of a finite tensor coefficient from derived induction to relative
cohomology. The hypothesis identifies its transpose after compact restriction
for every injective resolution of the normalized inducing module. -/
theorem rightCohomologicalInduction_compactHom_tensorEvaluation
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T D : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ D.V]
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z))
    (op : tensorProduct T D hC ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z))
    (a : (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z) ⟶
      (G D).obj ((ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)))
    (hact : ∀ I : CategoryTheory.InjectiveResolution (Q.normalizedCoinduced.{u, u, u} Z),
      let X := Q.normalizedCoinduced.{u, u, u} Z
      let V := (ResM).obj X
      let R := zuckermanDerived (hK) (hM) (r).coordinate.toCoalgHom.toLinearMap n
      let e := (Q.rightCohomologicalInduction_compactLieIso hC hB n Z).hom
      let I₀ := zuckermanLieRestrictionResolution P.k Q.ambient_preservesBracket
        (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactLieAtLeviGroup_inclusion hC)
        Q.ambient_adjoint_differential X I
      op ≫ e = (tensorRightHomIso hC T D).inv.app (R.obj V)
        (f ≫ e ≫ R.map a ≫
          (zuckermanDerivedTensorDualIsoObj (r) hC hB D (hK) (hM) V I₀ n).inv)) :
    let V := (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)
    let φ := (G T).map a ≫ (restrictCompactTensorDualCompIso (r) hC hB T D).hom.app V
    ((c) hCred hBred (tensorProduct T D hC) Z n).hom op =
      (CoH n).map φ (((c) hCred hBred T Z n).hom f) := by
  letI : EnoughInjectives (Representations.{u} Q.ambientPair) :=
    enoughInjectives Q.ambient_preservesBracket
  letI : EnoughInjectives (Representations.{u} MPair) := enoughInjectives (hM)
  let X : Representations.{u} Q.ambientPair := Q.normalizedCoinduced.{u, u, u} Z
  let V : Representations.{u} MPair := (ResM).obj X
  let I := CategoryTheory.InjectiveResolution.of X
  let I₀ : CategoryTheory.InjectiveResolution V := zuckermanLieRestrictionResolution P.k Q.ambient_preservesBracket
    (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactLieAtLeviGroup_inclusion hC)
    Q.ambient_adjoint_differential X I
  let R := zuckermanDerived (hK) (hM) (r).coordinate.toCoalgHom.toLinearMap n
  let e := Q.rightCohomologicalInduction_compactLieIso hC hB n Z
  let TU := tensorProduct T D hC
  let φ := (G T).map a ≫ (restrictCompactTensorDualCompIso (r) hC hB T D).hom.app V
  let J := CategoryTheory.InjectiveResolution.of V
  let b := R.map a ≫ (zuckermanDerivedTensorDualIsoObj (r) hC hB D (hK) (hM) V I₀ n).inv
  let t := (tensorRightHomIso hC T D).inv.app (R.obj V)
  have hres (W : Representations.{u} (KPair)) [FiniteDimensional ℂ W.V] :=
    LieCochain.zuckermanCompactHomIsoRelativeCohomology_resolution
      (H) (MPair) (HPair) (hM) (hi) hB (hinc) (hder) (hH) hBred
      (r) W (hK) (P.compactLiePair_full hC) hCred V J I₀ n
  have ht := LieCochain.zuckermanCompactHomIsoRelativeCohomology_tensorCoefficient_restricted
    (H) (MPair) (HPair) (hM) (hi) hB (hinc) (hder) (hH) hBred (r) hC T D (hK)
    (P.compactLiePair_full hC) hCred V a I₀ n
  exact evaluate_tensor_square e b t
    (Q.compactMultiplicityCohomologyIso hC hB hCred hBred T Z n)
    (Q.compactMultiplicityCohomologyIso hC hB hCred hBred TU Z n)
    ((CoH n).map φ) (hres T) (hres TU) ht f op (hact I)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact multiplicity comparison for actual right cohomological
induction commutes with evaluation by the ambient Lie algebra. -/
theorem rightCohomologicalInduction_compactHom_adjointAction
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    let X := Q.normalizedCoinduced.{u, u, u} Z
    let φ := (G T).map (Q.cohomologicalCompactAdjointCoefficient hC hB X) ≫
      (restrictCompactTensorDualCompIso (r) hC hB T (U)).hom.app ((ResM).obj X)
    ((c) hCred hBred (tensorProduct T (U) hC) Z n).hom ((act) f) =
      (CoH n).map φ (((c) hCred hBred T Z n).hom f) := by
  exact Q.rightCohomologicalInduction_compactHom_tensorEvaluation hC hB hCred hBred Z n T (U)
    f ((act) f) (Q.cohomologicalCompactAdjointCoefficient hC hB (Q.normalizedCoinduced.{u, u, u} Z))
    (fun I ↦ Q.zuckermanCompactLie_adjointAction hC hB _ I n T f)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
theorem compactRelativeCohomology_precomp
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T T' : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ T) (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    let V := (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)
    let ψ := tensorRightFactorMap hB V
      (finiteDualModuleMap hB ((restrictCompactFunctor (r)).map b))
    ((c) hCred hBred T' Z n).hom (b ≫ f) =
      (CoH n).map ψ (((c) hCred hBred T Z n).hom f) := by
  intro V ψ
  letI : EnoughInjectives (Representations.{u} MPair) := enoughInjectives (hM)
  let J := CategoryTheory.InjectiveResolution.of V
  have hb := LieCochain.zuckermanCompactHomIsoRelativeCohomology_precomp
    (H) (MPair) (HPair) (hM) (hi) hB (hinc) (hder) (hH) hBred (r) (hK)
    (P.compactLiePair_full hC) hCred T' V J b n
  exact evaluate_precomposition b (Q.rightCohomologicalInduction_compactLieIso hC hB n Z)
    (Q.compactMultiplicityCohomologyIso hC hB hCred hBred T Z n)
    (Q.compactMultiplicityCohomologyIso hC hB hCred hBred T' Z n)
    ((CoH n).map ψ) hb f

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact intertwiner into the tensor product with the adjoint
representation transfers the ambient Lie action between two compact
multiplicity spaces. -/
theorem rightCohomologicalInduction_compactHom_crossAction
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T T' : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ tensorProduct T (U) hC)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    let X := Q.normalizedCoinduced.{u, u, u} Z
    let V := (ResM).obj X
    let φ := (G T).map (Q.cohomologicalCompactAdjointCoefficient hC hB X) ≫
      (restrictCompactTensorDualCompIso (r) hC hB T (U)).hom.app V
    let ψ := tensorRightFactorMap hB V
      (finiteDualModuleMap hB ((restrictCompactFunctor (r)).map b))
    ((c) hCred hBred T' Z n).hom (b ≫ (act) f) =
      (CoH n).map (φ ≫ ψ) (((c) hCred hBred T Z n).hom f) := by
  intro X V φ ψ
  let TU := tensorProduct T (U) hC
  let fAdj : TU ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z) := (act) f
  calc
    ((c) hCred hBred T' Z n).hom (b ≫ fAdj) = (CoH n).map ψ (((c) hCred hBred TU Z n).hom fAdj) :=
      Q.compactRelativeCohomology_precomp hC hB hCred hBred Z n TU T' b fAdj
    _ = (CoH n).map ψ ((CoH n).map φ (((c) hCred hBred T Z n).hom f)) :=
      congrArg ((CoH n).map ψ)
        (Q.rightCohomologicalInduction_compactHom_adjointAction hC hB hCred hBred Z n T f)
    _ = _ := by
      let A := (CoH n).obj ((G T).obj V)
      let tgt := (CoH n).obj ((G T').obj V)
      let x : A := ((c) hCred hBred T Z n).hom f
      exact congrArg (fun k : A ⟶ tgt ↦ k x) ((CoH n).map_comp φ ψ).symm

end ClassicalFPP.ProperThetaStableParabolic
