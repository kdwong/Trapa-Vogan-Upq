import ClassicalFPP.PairTensorHomComplex
import ClassicalFPP.ZuckermanDerivedTensorHom
import ClassicalFPP.RelativePairTensorCoherence

noncomputable section

open CategoryTheory CategoryTheory.Limits ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

section Tensor

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (hB : AlgebraicPointsSeparate B)

local instance tensorRightExtLinear (T : Representations.{u} P) : (tensorRight T hB).Linear ℂ where
  map_smul := by
    intro X Y f c
    apply hom_ext
    apply TensorProduct.ext'
    intro x t
    change ((linearMap (c • f)).rTensor T.V) (x ⊗ₜ[ℂ] t) =
      c • ((linearMap f).rTensor T.V) (x ⊗ₜ[ℂ] t)
    rw [linearMap_smul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.smul_apply, TensorProduct.smul_tmul']

local instance tensorRightExtFiniteLimits (T : Representations.{u} P) :
    PreservesFiniteLimits (tensorRight T hB) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

local instance tensorRightExtFiniteColimits (T : Representations.{u} P) :
    PreservesFiniteColimits (tensorRight T hB) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

local instance tensorRightExtProjective (T : Representations.{u} P) [FiniteDimensional ℂ T.V] :
    (tensorRight T hB).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB T

variable [HasExt.{u} (Representations.{u} P)] (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (X Y : Representations.{u} P) (n : ℕ)

local notation "F" => tensorRight T hB
local notation "G" => tensorRight (finiteDualModule hB T) hB

local instance tensorRightExtInjective : (G).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (tensorDualAdjunction hB T)

local instance tensorRightExtDualFinite : FiniteDimensional ℂ (finiteDualModule hB T).V :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))

set_option backward.isDefEq.respectTransparency false in
/-- Tensor transposition on injective cochains represents the Ext map induced
by the tensor right adjoint and its unit. -/
theorem tensorHomInjectiveExt_comparison (I : CategoryTheory.InjectiveResolution Y) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (tensorRightHomIso hB X T).hom (.up ℕ)).app I.cocomplex) n ≫
        (injectiveHomologyIsoExt (RightDerived.mapInjectiveResolution (G) I) X n).hom =
      (injectiveHomologyIsoExt I (tensorProduct X T hB) n).hom ≫
        extAdjunctionMap (R := ℂ) (tensorDualAdjunction hB T) X Y n := by
  refine injectiveHomologyIsoExt_adjunction (tensorDualAdjunction hB T) I X _ ?_ n
  intro i f
  exact tensorRightHomIso_hom_app hB X T (I.cocomplex.X i) f

set_option backward.isDefEq.respectTransparency false in
/-- Tensor transposition on projective cochains represents the same Ext map. -/
theorem tensorHomProjectiveExt_comparison (J : CategoryTheory.ProjectiveResolution X) :
    HomologicalComplex.homologyMap (tensorHomCochainIso hB T J.complex Y).hom n ≫
        (projectiveHomologyIsoExt (R := ℂ) J ((G).obj Y) n).hom =
      (projectiveHomologyIsoExt (R := ℂ) ((F).mapProjectiveResolution J) Y n).hom ≫
        extAdjunctionMap (R := ℂ) (tensorDualAdjunction hB T) X Y n := by
  refine projectiveHomologyIsoExt_adjunction (tensorDualAdjunction hB T) J _ ?_ n
  intro i f
  exact tensorRightHomIso_hom_app hB (J.complex.X i) T Y f

end Tensor

attribute [local instance] tensorRightExtLinear tensorRightExtFiniteLimits tensorRightExtFiniteColimits

section Restriction

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (hC : AlgebraicPointsSeparate C)
  (hB : AlgebraicPointsSeparate B) (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (X : Representations.{u} P) [HasExt.{u} (Representations.{u} Q)]
  (Y : Representations.{u} Q) (I : CategoryTheory.InjectiveResolution Y) (n : ℕ)

local notation "T₀" => restrictCompact r T
local notation "X₀" => restrictCompact r X
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "c" => Iso.app (restrictCompactTensorIso r hC hB T) X

local instance tensorRightExtRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Ext comparison for the derived Zuckerman projection first identifies
the restricted tensor source and then applies the Ext adjunction. -/
theorem zuckermanRestrictedTensorExtIso_canonical :
    (zuckermanRestrictedTensorExtIso r hC hB T X Y I n).hom =
      extPrecomposition (R := ℂ) (c).inv Y n ≫
        extAdjunctionMap (R := ℂ) (tensorDualAdjunction hB (T₀)) (X₀) Y n := by
  let I₀ := zuckermanTensorDualResolution r hB T Y I
  let E := injectiveHomologyIsoExt (R := ℂ) I (restrictCompact r (tensorProduct X T hC)) n
  let E' := injectiveHomologyIsoExt (R := ℂ) I (tensorProduct (X₀) (T₀) hB) n
  let E₀ := injectiveHomologyIsoExt (R := ℂ) I₀ (X₀) n
  let p := injectiveExtCochainPrecomp (R := ℂ) I (c).inv
  let t := (NatTrans.mapHomologicalComplex (tensorRightHomIso hB (X₀) (T₀)).hom (.up ℕ)).app I.cocomplex
  let a := extAdjunctionMap (R := ℂ) (tensorDualAdjunction hB (T₀)) (X₀) Y n
  let q := (NatTrans.mapHomologicalComplex
    (zuckermanRestrictedTensorHomIso r hC hB T X).hom (.up ℕ)).app I.cocomplex
  have hq : q = p ≫ t := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  have ht : HomologicalComplex.homologyMap t n ≫ E₀.hom = E'.hom ≫ a :=
    tensorHomInjectiveExt_comparison hB (T₀) (X₀) Y n I
  have hp : HomologicalComplex.homologyMap p n ≫ E'.hom =
        E.hom ≫ extPrecomposition (R := ℂ) (c).inv Y n :=
    injectiveHomologyIsoExt_precomp I (c).inv n
  change E.inv ≫ HomologicalComplex.homologyMap q n ≫ E₀.hom = _
  rw [hq, HomologicalComplex.homologyMap_comp, Category.assoc, ht, reassoc_of% hp,
    Iso.inv_hom_id_assoc]

end Restriction

end ClassicalFPP.Representations

namespace ClassicalFPP.LieCochain

open Representations

universe u

attribute [local instance] Representations.tensorRightExtLinear Representations.tensorRightExtFiniteLimits
  Representations.tensorRightExtFiniteColimits

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  (T U : Representations.{u} P) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]
  [HasExt.{u} (Representations.{u} P)]

local instance relativeTensorExtFinite : FiniteDimensional ℂ (tensorProduct T U hB).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))

local instance relativeTensorExtProjective : (tensorRight U hB).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB U

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor transposition for the standard relative resolution agrees
with the Ext map induced by the tensor adjunction. -/
theorem relativePairTensorExtIso_canonical (V : Representations.{u} P) (n : ℕ) :
    (relativePairTensorExtIso H P Q hP hi hB hinc hder hQ hred T U V n).hom =
      extAdjunctionMap (R := ℂ) (tensorDualAdjunction hB U) T V n := by
  let J := relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T
  let Em := projectiveHomologyIsoExt (R := ℂ) ((tensorRight U hB).mapProjectiveResolution J) V n
  let E := projectiveHomologyIsoExt (R := ℂ) J ((tensorRight (finiteDualModule hB U) hB).obj V) n
  let t := HomologicalComplex.homologyMap (tensorHomCochainIso hB U J.complex V).hom n
  let a := extAdjunctionMap (R := ℂ) (tensorDualAdjunction hB U) T V n
  have ht : t ≫ E.hom = Em.hom ≫ a := tensorHomProjectiveExt_comparison hB U T V n J
  change Em.inv ≫ t ≫ E.hom = a
  rw [ht, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Precomposition on Ext is carried to the coefficient map given by the
contragredient in the relative-cohomology comparison. -/
theorem relativePairExtIsoCohomology_precomp (a : T ⟶ U) (V : Representations.{u} P) (n : ℕ) :
    extPrecomposition (R := ℂ) a V n ≫
        (relativePairExtIsoCohomology H P Q hP hi hB hinc hder hQ hred T V n).hom =
      (relativePairExtIsoCohomology H P Q hP hi hB hinc hder hQ hred U V n).hom ≫
        HomologicalComplex.homologyMap
          (relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
            (tensorRightFactorMap hB V (finiteDualModuleMap hB a))) n := by
  let J := relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T
  let J' := relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred U
  let E := projectiveHomologyIsoExt (R := ℂ) J V n
  let E' := projectiveHomologyIsoExt (R := ℂ) J' V n
  let γ := relativePairTensorCochainPrecomp H P Q hP hi hB hinc hder hQ hred T a V
  let b := (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T V).hom
  let b' := (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred U V).hom
  let δ := relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
    (tensorRightFactorMap hB V (finiteDualModuleMap hB a))
  let p := extPrecomposition (R := ℂ) a V n
  have he : HomologicalComplex.homologyMap γ n ≫ E.hom = E'.hom ≫ p :=
    projectiveHomologyIsoExt_precomp J J' a
      (relativePairTensorResolutionHom H P Q hP hi hB hinc hder hQ hred T a) V n
  have he' : p ≫ E.inv = E'.inv ≫ HomologicalComplex.homologyMap γ n := by
    apply (cancel_mono E.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, he, Iso.inv_hom_id_assoc]
  have hc : HomologicalComplex.homologyMap γ n ≫ HomologicalComplex.homologyMap b n =
      HomologicalComplex.homologyMap b' n ≫ HomologicalComplex.homologyMap δ n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun f ↦ HomologicalComplex.homologyMap f n)
      (relativePairTensorCochainIso_precomp H P Q hP hi hB hinc hder hQ hred T a V)
  change p ≫ (E.inv ≫ HomologicalComplex.homologyMap b n) =
    (E'.inv ≫ HomologicalComplex.homologyMap b' n) ≫ HomologicalComplex.homologyMap δ n
  rw [← Category.assoc p, he', Category.assoc, Category.assoc, hc]

end ClassicalFPP.LieCochain
