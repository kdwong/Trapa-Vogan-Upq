import ClassicalFPP.PairRestrictedDualRestriction
import ClassicalFPP.DerivedEnvelopingEvaluation
import ClassicalFPP.EnvelopingPBWPair
import ClassicalFPP.RightInductionCrossCompactAction
import ClassicalFPP.RightInductionCrossCoefficientEvaluation
import ClassicalFPP.ParabolicCompactPBW
import ClassicalFPP.FixedEnvelopingLieRestriction

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct


namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

private theorem transpose_postcompose_inv {C : Type*} [Category* C]
    {S T U V W X Y : C} {f : T ⟶ S} {a : S ⟶ U} {b : U ⟶ V} {c : V ⟶ W}
    {p : W ≅ X} {e : S ⟶ Y} {m : Y ⟶ X} {r : T ⟶ V} {z : T ⟶ W}
    (hs : a ≫ b ≫ c ≫ p.hom = e ≫ m) (hb : z = r ≫ c) (ha : r = f ≫ a ≫ b) :
    z = f ≫ e ≫ m ≫ p.inv := by
  have h : a ≫ b ≫ c = (e ≫ m) ≫ p.inv :=
    p.eq_comp_inv.mpr (by simpa only [Category.assoc] using hs)
  rw [hb, ha, Category.assoc, Category.assoc, h, Category.assoc]

section TensorRestriction

variable {A g h : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {K : GKCoordinates A h} [K.Presentation]
  (i : h →ₗ⁅ℂ⁆ g) (hi : i.comp K.inclusion = P.inclusion)
  (ha : (i.toLinearMap.rTensor A).comp K.adjoint.coact = P.adjoint.coact.comp i.toLinearMap)
  (hA : AlgebraicPointsSeparate A) (E : Representations.{u} P)
  (μ : tensorRight E hA ⟶ 𝟭 (Representations.{u} P))

local notation "Res" => restrictLieFunctor i hi ha
local notation "Eₖ" => Functor.obj (Res) E
local notation "F" => tensorRight Eₖ hA

/-- Restriction carries a tensor evaluation to a natural transformation on the
restricted functor, with the same value on pure tensors. -/
private def restrictedTensorEvaluation : (Res) ⋙ (F) ⟶ 𝟭 _ ⋙ (Res) :=
  (restrictLieTensorIso i hi ha hA E).inv ≫ Functor.whiskerRight μ (Res)

local notation "Ev" => restrictedTensorEvaluation i hi ha hA E μ

private def restrictedTensorOperation {T : Representations.{u} K} {X : Representations.{u} P}
    (f : T ⟶ (Res).obj X) : tensorProduct T Eₖ hA ⟶ (Res).obj X :=
  (F).map f ≫ (Ev).app X

local notation "Op" => restrictedTensorOperation i hi ha hA E μ

private theorem restrictedTensorOperation_apply {T : Representations.{u} K}
    {X : Representations.{u} P} (f : T ⟶ (Res).obj X) (v : T.V) (a : E.V) :
    linearMap ((Op) f) (v ⊗ₜ[ℂ] a) = linearMap (μ.app X) (linearMap f v ⊗ₜ[ℂ] a) := by
  let e := (restrictLieTensorIso i hi ha hA E).app X
  have he (z : X.V ⊗[ℂ] E.V) : linearMap e.inv z = z := by
    have h := LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) z
    exact h
  exact congrArg (linearMap (μ.app X)) (he (linearMap f v ⊗ₜ[ℂ] a))

private theorem restrictedTensorOperation_naturality {T : Representations.{u} K}
    {X Y : Representations.{u} P} (f : T ⟶ (Res).obj X) (q : X ⟶ Y) :
    (Op) (f ≫ (Res).map q) = (Op) f ≫ (Res).map q := by
  have h : (F).map ((Res).map q) ≫ (Ev).app Y = (Ev).app X ≫ (Res).map q :=
    (Ev).naturality q
  unfold restrictedTensorOperation
  rw [Functor.map_comp, Category.assoc, h, Category.assoc]

variable [FiniteDimensional ℂ E.V]
local instance : FiniteDimensional ℂ (Eₖ).V := inferInstanceAs (FiniteDimensional ℂ E.V)
local notation "μᵛ" => transposeTensorEvaluation hA E μ
local notation "eK" => restrictLieTensorDualIso i hi ha hA E

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem restrictedTensorOperation_transpose
    {T : Representations.{u} K} {X : Representations.{u} P} (f : T ⟶ (Res).obj X) :
    (tensorRightHomIso hA T Eₖ).hom.app ((Res).obj X)
      ((Op) f) =
    f ≫ (Res).map ((μᵛ).app X) ≫ (eK).hom.app X := by
  let Y := (Res).obj X
  let a := (Op) f
  rw [tensorRightHomIso_hom_app]
  apply hom_ext
  apply LinearMap.ext
  intro t
  apply (tensorDualEval hA Eₖ Y).injective
  apply LinearMap.ext
  intro x
  change tensorDualEval hA Eₖ Y
    (linearMap ((tensorDualAdjunction hA Eₖ).homEquiv T Y a) t) x =
    tensorDualEval hA Eₖ Y
      (linearMap ((eK).hom.app X) (linearMap ((μᵛ).app X) (linearMap f t))) x
  rw [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change tensorDualEval hA Eₖ Y
      (linearMap (tensorDualHomLinearEquiv hA Eₖ T Y a) t) x =
    tensorDualEval hA Eₖ Y
      (linearMap ((eK).hom.app X) (linearMap ((μᵛ).app X) (linearMap f t))) x
  rw [tensorDualHomLinearEquiv_apply_eval, restrictLieTensorDualIso_hom_apply i hi ha hA E X]
  exact (restrictedTensorOperation_apply i hi ha hA E μ f t x).trans
    (transposeTensorEvaluation_apply hA E μ X (linearMap f t) x).symm

end TensorRestriction

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B) (d : ℕ)

include Q

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "r" => Q.compactPairRestriction
local notation "s" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hp" => P.compactLiePair_adjoint hC
local notation "hq" => Q.compactLieAtLeviGroup_adjoint hC
local notation "ip" => P.compactLiePair_inclusion hC
local notation "iq" => Q.compactLieAtLeviGroup_inclusion hC
local notation "dp" => P.adjoint_differential
local notation "dq" => Q.ambient_adjoint_differential
local notation "ResK" => restrictLieFunctor P.k.incl ip hp
local notation "ResM" => restrictLieFunctor P.k.incl iq hq

local notation "E" => envelopingPBWPair P.pairCoordinates P.preservesBracket hC dp d
local notation "E₀" => restrictCompact r E
local notation "Eₖ" => (ResK).obj E
local notation "Eₖ₀" => restrictCompact s Eₖ
local notation "j" => envelopingPBWEmbedding P.pairCoordinates P.preservesBracket hC dp d

local instance : FiniteDimensional ℂ (E).V :=
  envelopingPBWPair_finite P.pairCoordinates P.preservesBracket hC dp d
local instance : FiniteDimensional ℂ (E₀).V := inferInstanceAs (FiniteDimensional ℂ (E).V)
local instance : FiniteDimensional ℂ (Eₖ).V := inferInstanceAs (FiniteDimensional ℂ (E).V)
local instance : FiniteDimensional ℂ (Eₖ₀).V := inferInstanceAs (FiniteDimensional ℂ (E).V)

private theorem restrictedPBWEmbedding_atPoint (p : B →ₐ[ℂ] ℂ) (v : (E₀).V) :
    j (atPoint p (E₀).coaction v) = atPoint p Q.ambientEnvelopingCoaction (j v) := by
  let p₀ := p.comp (r).coordinate.toAlgHom
  have h₁ : atPoint p (E₀).coaction v = atPoint p₀ (E).coaction v :=
    restrictCompact_atPoint r E p v
  have h₂ : atPoint p Q.ambientEnvelopingCoaction (j v) =
      atPoint p₀ (EnvelopingCoaction.comodule P.adjoint P.preservesBracket) (j v) := by
    change LinearMap.tensorComponent p.toLinearMap
      (EnvelopingCoaction.algebraMap Q.ambientPair.adjoint Q.ambient_preservesBracket (j v)) = _
    rw [(r).enveloping_adjoint P.preservesBracket Q.ambient_preservesBracket,
      LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  rw [h₁, h₂]
  exact envelopingPBWEmbedding_atPoint P.pairCoordinates P.preservesBracket hC dp d p₀ v

local notation "μ" => envelopingEvaluation P.preservesBracket hC E j
  (envelopingPBWEmbedding_action P.pairCoordinates P.preservesBracket hC dp d)
  (envelopingPBWEmbedding_atPoint P.pairCoordinates P.preservesBracket hC dp d)

local notation "ν" => envelopingEvaluation Q.ambient_preservesBracket hB E₀ j
  (envelopingPBWEmbedding_action P.pairCoordinates P.preservesBracket hC dp d)
  (Q.restrictedPBWEmbedding_atPoint hC d)

private theorem restrictCompact_envelopingEvaluation (X : Representations.{u} P.pairCoordinates) :
    (restrictCompactTensorIso r hC hB E).hom.app X ≫ (ν).app ((restrictCompactFunctor r).obj X) =
      (restrictCompactFunctor r).map ((μ).app X) := by
  apply hom_ext
  apply TensorProduct.ext'
  intro v t
  rfl

local notation "μᵛ" => transposeTensorEvaluation hC E μ
local notation "νᵛ" => transposeTensorEvaluation hB E₀ ν
local notation "eK" => restrictLieTensorDualIso P.k.incl ip hp hC E
local notation "eC" => zuckermanLieRestrictionCoefficientIso P.k r s rfl hB hp hq ip iq E
local notation "G" => tensorRight (finiteDualModule hB Eₖ₀) hB
local notation "Gₖ" => tensorRight (finiteDualModule hC Eₖ) hC

/-- The transpose of enveloping evaluation on the normalized inducing
coefficient, after compact Lie restriction. -/
def cohomologicalCompactPBWCoefficient (X : Representations.{u} Q.ambientPair) :
    (ResM).obj X ⟶ (G).obj ((ResM).obj X) :=
  (ResM).map ((νᵛ).app X) ≫ (eC).hom.app X

omit Q in
set_option maxHeartbeats 1800000 in
/-- Compact multiplicity evaluation by a finite step of the actual
ambient enveloping algebra. -/
def compactHom_envelopingPBWAction (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    {T : Representations.{u} K} {X : Representations.{u} P.pairCoordinates} (f : T ⟶ (ResK).obj X) :
    tensorProduct T Eₖ hC ⟶ (ResK).obj X :=
  restrictedTensorOperation P.k.incl ip hp hC E μ f

@[simp] theorem compactHom_envelopingPBWAction_apply
    {T : Representations.{u} K} {X : Representations.{u} P.pairCoordinates} (f : T ⟶ (ResK).obj X)
    (v : T.V) (a : (Eₖ).V) :
    linearMap (Q.compactHom_envelopingPBWAction hC d f) (v ⊗ₜ[ℂ] a) =
      (UniversalEnvelopingAlgebra.lift ℂ X.action) (j a) (linearMap f v) :=
  (restrictedTensorOperation_apply P.k.incl ip hp hC E μ f v a).trans
    (envelopingEvaluation_apply P.preservesBracket hC E j
      (envelopingPBWEmbedding_action P.pairCoordinates P.preservesBracket hC dp d)
      (envelopingPBWEmbedding_atPoint P.pairCoordinates P.preservesBracket hC dp d)
      X (linearMap f v) a)

/-- Evaluation by ambient enveloping operators is natural in the
module on which those operators act. -/
theorem compactHom_envelopingPBWAction_postcompose
    {T : Representations.{u} K} {X Y : Representations.{u} P.pairCoordinates}
    (f : T ⟶ (ResK).obj X) (q : X ⟶ Y) :
    Q.compactHom_envelopingPBWAction hC d (f ≫ (ResK).map q) =
      Q.compactHom_envelopingPBWAction hC d f ≫ (ResK).map q :=
  restrictedTensorOperation_naturality P.k.incl ip hp hC E μ f q

private theorem compactHom_envelopingPBWAction_transpose
    {T : Representations.{u} K} {X : Representations.{u} P.pairCoordinates} (f : T ⟶ (ResK).obj X) :
    (tensorRightHomIso hC T Eₖ).hom.app ((ResK).obj X)
      (Q.compactHom_envelopingPBWAction hC d f) =
    f ≫ (ResK).map ((μᵛ).app X) ≫ (eK).hom.app X :=
  restrictedTensorOperation_transpose P.k.incl ip hp hC E μ f

local notation "Γ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "Γₖ" => zuckermanDerived hK hM Q.restriction.toCoalgHom.toLinearMap
local notation "eR" => Q.zuckermanDerived_compactLieIso hC hB
local notation "Iₖ" => zuckermanLieRestrictionResolution P.k Q.ambient_preservesBracket hq iq dq

/-- The compact Lie comparison on derived Zuckerman induction carries
finite enveloping-operator evaluation to evaluation on the inducing
coefficient. -/
theorem zuckermanCompactLie_envelopingPBWAction
    (X : Representations.{u} Q.ambientPair) (I : CategoryTheory.InjectiveResolution X) (n : ℕ)
    (T : Representations.{u} K) (f : T ⟶ (ResK).obj ((Γ n).obj X)) :
    Q.compactHom_envelopingPBWAction hC d f ≫ (eR n).hom.app X =
      (tensorRightHomIso hC T Eₖ).inv.app ((Γₖ n).obj ((ResM).obj X))
        (f ≫ (eR n).hom.app X ≫ (Γₖ n).map (Q.cohomologicalCompactPBWCoefficient hC hB d X) ≫
          (zuckermanDerivedTensorDualIsoObj s hC hB Eₖ hK hM ((ResM).obj X)
            (Iₖ X I) n).inv) := by
  let Z := (Γ n).obj X
  let W := (Γₖ n).obj ((ResM).obj X)
  let e := (eR n).hom.app X
  let p := zuckermanDerivedTensorDualIsoObj s hC hB Eₖ hK hM ((ResM).obj X) (Iₖ X I) n
  let m := (Γₖ n).map (Q.cohomologicalCompactPBWCoefficient hC hB d X)
  let b := Q.compactHom_envelopingPBWAction hC d f
  let u := tensorRightHomIso hC T Eₖ
  have hs : (ResK).map ((μᵛ).app Z) ≫ (eK).hom.app Z ≫ (Gₖ).map e ≫ p.hom = e ≫ m :=
    zuckermanDerivedLieRestriction_tensorEvaluation P.k r s rfl hC hB P.preservesBracket
      Q.ambient_preservesBracket hp hq ip iq dp dq hK hM E μ ν
      (Q.restrictCompact_envelopingEvaluation hC hB d) X I n
  have hb : (u.hom.app W).hom (b ≫ e) =
      (u.hom.app ((ResK).obj Z)).hom b ≫ (Gₖ).map e := by
    rw [tensorRightHomIso_hom_app, tensorRightHomIso_hom_app]
    exact (tensorDualAdjunction hC Eₖ).homEquiv_naturality_right b e
  have ha : (u.hom.app ((ResK).obj Z)).hom b =
      f ≫ (ResK).map ((μᵛ).app Z) ≫ (eK).hom.app Z :=
    Q.compactHom_envelopingPBWAction_transpose hC d f
  have ht := transpose_postcompose_inv (p := p) hs hb ha
  exact (u.app W).toLinearEquiv.injective
    (ht.trans ((u.app W).toLinearEquiv.apply_symm_apply (f ≫ e ≫ m ≫ p.inv)).symm)



local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hL" => Q.compactLeviTangentPair_full hC hB

local notation:max "CoH" n:arg =>
  LieCochain.relativePairCoefficientCochainFunctor H M L hM hi hB hinc hder hL ⋙
    HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n

local notation:max "Gᵀ" T:arg => tensorRight (finiteDualModule hB (restrictCompact s T)) hB
local notation "c" => Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB
local notation:max "Act" f:arg => Q.compactHom_envelopingPBWAction hC d f
set_option hygiene false in
local notation:max "Xind" Z:arg => Q.normalizedCoinduced.{u, u, u} Z
local notation:max "Yind" Z:arg => (ResM).obj (Xind Z)
local notation:max "Φ" Z:arg T:arg => (Gᵀ T).map (Q.cohomologicalCompactPBWCoefficient hC hB d (Xind Z)) ≫
  (restrictCompactTensorDualCompIso s hC hB T Eₖ).hom.app (Yind Z)
local notation:max "Ψ" Z:arg b:arg => tensorRightFactorMap hB (Yind Z)
  (finiteDualModuleMap hB ((restrictCompactFunctor s).map b))

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj
local instance (T : Representations.{u} K) [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (tensorProduct T Eₖ hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (Eₖ).V))

set_option backward.isDefEq.respectTransparency false in
/-- The relative cohomology comparison commutes with evaluation by a
finite step of the ambient enveloping algebra. -/
theorem rightCohomologicalInduction_compactHom_envelopingPBWAction
    (hCred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    (c hCred hBred (tensorProduct T Eₖ hC) Z n).hom (Act f) =
      (CoH n).map (Φ Z T) ((c hCred hBred T Z n).hom f) := by
  exact Q.rightCohomologicalInduction_compactHom_tensorEvaluation hC hB hCred hBred Z n T Eₖ
    f (Act f) (Q.cohomologicalCompactPBWCoefficient hC hB d (Xind Z))
    (fun I ↦ Q.zuckermanCompactLie_envelopingPBWAction hC hB d (Xind Z) I n T f)

set_option maxHeartbeats 1550000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient formula for an operator on multiplicities is preserved
by precomposition with a compact intertwiner. -/
private theorem compactHom_precompose_evaluation
    (hCred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T T' S : Representations.{u} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    [FiniteDimensional ℂ S.V] (b : T' ⟶ S)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z))
    (g : S ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z))
    (φ : (Gᵀ T).obj (Yind Z) ⟶ (Gᵀ S).obj (Yind Z))
    (ha : (c hCred hBred S Z n).hom g = (CoH n).map φ ((c hCred hBred T Z n).hom f)) :
    (c hCred hBred T' Z n).hom (b ≫ g) =
      (CoH n).map (φ ≫ Ψ Z b) ((c hCred hBred T Z n).hom f) := by
  let ψ := Ψ Z b
  have h := Q.compactRelativeCohomology_precomp hC hB hCred hBred Z n S T' b g
  let V := (CoH n).obj ((Gᵀ T).obj (Yind Z))
  let V' := (CoH n).obj ((Gᵀ T').obj (Yind Z))
  let x : V := (c hCred hBred T Z n).hom f
  have he : (CoH n).map ψ ((CoH n).map φ x) = (CoH n).map (φ ≫ ψ) x :=
    congrArg (fun k : V ⟶ V' ↦ k x) ((CoH n).map_comp φ ψ).symm
  exact h.trans ((congrArg ((CoH n).map ψ) ha).trans he)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact intertwiner into the tensor product with a finite PBW
coefficient transfers all of its operators between compact multiplicity spaces. -/
theorem rightCohomologicalInduction_compactHom_envelopingCrossAction
    (hCred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T T' : Representations.{u} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ tensorProduct T Eₖ hC) (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    (c hCred hBred T' Z n).hom (b ≫ Act f) =
      (CoH n).map (Φ Z T ≫ Ψ Z b) ((c hCred hBred T Z n).hom f) := by
  exact Q.compactHom_precompose_evaluation hC hB hCred hBred Z n T T'
    (tensorProduct T Eₖ hC) b f (Act f) (Φ Z T)
    (Q.rightCohomologicalInduction_compactHom_envelopingPBWAction hC hB d hCred hBred Z n T f)

end ClassicalFPP.ProperThetaStableParabolic
