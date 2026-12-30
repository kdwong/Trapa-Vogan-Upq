import ClassicalFPP.PairFiniteBidual
import ClassicalFPP.PairCoinvariantAdjunction
import ClassicalFPP.ZuckermanTensorProjection
import Mathlib.CategoryTheory.Whiskering

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

section TensorCoefficient

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (hB : AlgebraicPointsSeparate B)

/-- Apply a morphism to the right tensor factor. -/
def tensorRightFactorMap (X : Representations.{u} P) {Y Y' : Representations.{u} P}
    (f : Y ⟶ Y') : tensorProduct X Y hB ⟶ tensorProduct X Y' hB :=
  ofMap ((linearMap f).lTensor X.V) (by
    refine ⟨fun x z ↦ ?_, ?_⟩
    · let L := (linearMap f).lTensor X.V
      have h : L.comp ((tensorProduct X Y hB).action x) =
          ((tensorProduct X Y' hB).action x).comp L := by
        apply TensorProduct.ext'
        intro v w
        have hf : linearMap f (Y.action x w) = Y'.action x (linearMap f w) :=
          (morphism_intertwines f).1 x w
        change L ((tensorProduct X Y hB).action x (v ⊗ₜ[ℂ] w)) =
          (tensorProduct X Y' hB).action x (v ⊗ₜ[ℂ] linearMap f w)
        rw [tensorProduct_action_tmul X Y hB, tensorProduct_action_tmul X Y' hB, map_add]
        change X.action x v ⊗ₜ[ℂ] linearMap f w + v ⊗ₜ[ℂ] linearMap f (Y.action x w) =
          X.action x v ⊗ₜ[ℂ] linearMap f w + v ⊗ₜ[ℂ] Y'.action x (linearMap f w)
        rw [hf]
      exact DFunLike.congr_fun h z
    · let _ := X.coaction
      let _ := Y.coaction
      let _ := Y'.coaction
      let _ := tensor ℂ B X.V Y.V
      let _ := tensor ℂ B X.V Y'.V
      let F : Hom ℂ B Y.V Y'.V := ⟨linearMap f, (morphism_intertwines f).2.symm⟩
      unfold Representations.coact
      rw [tensorProduct_coaction, tensorProduct_coaction]
      exact (Hom.tensorMap (Hom.id ℂ B X.V) F).map_coact.symm)

/-- A morphism of right tensor factors gives a natural transformation of tensor functors. -/
def tensorRightFactorNatTrans {Y Y' : Representations.{u} P} (f : Y ⟶ Y') :
    tensorRight Y hB ⟶ tensorRight Y' hB where
  app X := tensorRightFactorMap hB X f
  naturality _ _ _ := hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- An isomorphism of the fixed tensor coefficient induces a natural isomorphism of tensor functors. -/
def tensorRightFactorIso {Y Y' : Representations.{u} P} (e : Y ≅ Y') :
    tensorRight Y hB ≅ tensorRight Y' hB :=
  NatIso.ofComponents (fun X ↦
    { hom := tensorRightFactorMap hB X e.hom
      inv := tensorRightFactorMap hB X e.inv
      hom_inv_id := by
        apply hom_ext
        apply TensorProduct.ext'
        intro v w
        change v ⊗ₜ[ℂ] linearMap e.inv (linearMap e.hom w) = v ⊗ₜ[ℂ] w
        exact congrArg (fun y : Y.V ↦ v ⊗ₜ[ℂ] y)
          (LinearMap.congr_fun (congrArg (fun f : Y ⟶ Y ↦ linearMap f) e.hom_inv_id) w)
      inv_hom_id := by
        apply hom_ext
        apply TensorProduct.ext'
        intro v w
        change v ⊗ₜ[ℂ] linearMap e.hom (linearMap e.inv w) = v ⊗ₜ[ℂ] w
        exact congrArg (fun y : Y'.V ↦ v ⊗ₜ[ℂ] y)
          (LinearMap.congr_fun (congrArg (fun f : Y' ⟶ Y' ↦ linearMap f) e.inv_hom_id) w) })
    (fun {_ _} f ↦ (tensorRightFactorNatTrans hB e.hom).naturality f)


section

set_option allowUnsafeReducibility true in
attribute [local reducible] Langlands.HarishChandra.ofActions

/-- Tensor–Hom transposition carries precomposition in the tensor factor to
postcomposition with its contragredient map. -/
theorem tensorDualHomLinearEquiv_precomp_factor {T T' : Representations.{u} P}
    [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (a : T ⟶ T') {X Y : Representations.{u} P} (f : (tensorRight T' hB).obj X ⟶ Y) :
    tensorDualHomLinearEquiv hB T X Y (tensorRightFactorMap hB X a ≫ f) =
      tensorDualHomLinearEquiv hB T' X Y f ≫
        tensorRightFactorMap hB Y (finiteDualModuleMap hB a) := by
  apply hom_ext
  apply LinearMap.ext
  intro x
  apply (tensorDualEval hB T Y).injective
  apply LinearMap.ext
  intro t
  let b := tensorRightFactorMap hB Y (finiteDualModuleMap hB a)
  have he (z : (tensorProduct Y (finiteDualModule hB T') hB).V) :
      tensorDualEval hB T Y (linearMap b z) t = tensorDualEval hB T' Y z (linearMap a t) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
    | tmul y φ =>
      change tensorDualEval hB T Y (y ⊗ₜ[ℂ] linearMap (finiteDualModuleMap hB a) φ) t =
        tensorDualEval hB T' Y (y ⊗ₜ[ℂ] φ) (linearMap a t)
      rw [tensorDualEval_tmul, tensorDualEval_tmul, finiteDualModuleMap_apply]
  change tensorDualEval hB T Y (linearMap
      (tensorDualHomLinearEquiv hB T X Y (tensorRightFactorMap hB X a ≫ f)) x) t =
    tensorDualEval hB T Y (linearMap b (linearMap (tensorDualHomLinearEquiv hB T' X Y f) x)) t
  rw [tensorDualHomLinearEquiv_apply_eval, he, tensorDualHomLinearEquiv_apply_eval]
  rfl

end

variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

/-- The coinvariants of a tensor with the contragredient are left adjoint to tensoring
the trivial coefficient module with the original finite-dimensional module. -/
def tensorCoinvariantAdjunction :
    tensorRight (finiteDualModule hB T) hB ⋙ coinvariantFunctor P ⊣
      trivialCoefficientsFunctor P ⋙ tensorRight T hB :=
  ((tensorDualAdjunction hB (finiteDualModule hB T)).comp (coinvariantAdjunction P)).ofNatIsoRight
    (Functor.isoWhiskerLeft (trivialCoefficientsFunctor P)
      (tensorRightFactorIso hB (finiteDualModuleBidualIso hB T).symm))


set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the tensor–coinvariant adjunction, precomposition with the contragredient
of a tensor-factor map corresponds to postcomposition with the original map. -/
theorem tensorCoinvariantAdjunction_homEquiv_factor {T' : Representations.{u} P}
    [FiniteDimensional ℂ T'.V] (a : T ⟶ T') (X : Representations.{u} P) (W : ModuleCat.{u} ℂ)
    (f : coinvariantSpace (tensorProduct X (finiteDualModule hB T) hB) ⟶ W) :
    (tensorCoinvariantAdjunction hB T').homEquiv X W
        ((coinvariantFunctor P).map (tensorRightFactorMap hB X (finiteDualModuleMap hB a)) ≫ f) =
      (tensorCoinvariantAdjunction hB T).homEquiv X W f ≫
        tensorRightFactorMap hB (trivialCoefficients P W) a := by
  let U := finiteDualModule hB T
  let U' := finiteDualModule hB T'
  let d : U' ⟶ U := finiteDualModuleMap hB a
  let d' := finiteDualModuleMap hB d
  let b := tensorRightFactorMap hB X d
  let W₀ := trivialCoefficients P W
  let i := finiteDualModuleBidualIso hB T
  let i' := finiteDualModuleBidualIso hB T'
  let f₀ := coinvariantProjection (tensorProduct X U hB) ≫ (trivialCoefficientsFunctor P).map f
  have hf : coinvariantProjection (tensorProduct X U' hB) ≫
      (trivialCoefficientsFunctor P).map ((coinvariantFunctor P).map b ≫ f) = b ≫ f₀ :=
    hom_ext rfl
  have hi : a ≫ i'.hom = i.hom ≫ d' := by
    apply hom_ext
    apply LinearMap.ext
    intro t
    apply LinearMap.ext
    intro ω
    rfl
  have hd : d' ≫ i'.inv = i.inv ≫ a := by
    apply (cancel_epi i.hom).mp
    rw [← Category.assoc, ← hi, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have ht : tensorRightFactorMap hB W₀ d' ≫ tensorRightFactorMap hB W₀ i'.inv =
      tensorRightFactorMap hB W₀ i.inv ≫ tensorRightFactorMap hB W₀ a := by
    apply hom_ext
    apply TensorProduct.ext'
    intro w z
    exact congrArg (fun t : T'.V ↦ w ⊗ₜ[ℂ] t)
      (LinearMap.congr_fun (congrArg (fun f ↦ linearMap f) hd) z)
  simp only [tensorCoinvariantAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.comp_homEquiv, coinvariantAdjunction, tensorDualAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  change tensorDualHomLinearEquiv hB U' X W₀
      (coinvariantProjection (tensorProduct X U' hB) ≫
        (trivialCoefficientsFunctor P).map ((coinvariantFunctor P).map b ≫ f)) ≫
      tensorRightFactorMap hB W₀ i'.inv =
    (tensorDualHomLinearEquiv hB U X W₀ f₀ ≫ tensorRightFactorMap hB W₀ i.inv) ≫
      tensorRightFactorMap hB W₀ a
  let p := tensorDualHomLinearEquiv hB U X W₀ f₀
  let q := tensorRightFactorMap hB W₀ i'.inv
  have hs : tensorDualHomLinearEquiv hB U' X W₀ (b ≫ f₀) =
      p ≫ tensorRightFactorMap hB W₀ d' :=
    tensorDualHomLinearEquiv_precomp_factor hB d f₀
  calc
    _ = tensorDualHomLinearEquiv hB U' X W₀ (b ≫ f₀) ≫ q :=
      congrArg (fun g ↦ tensorDualHomLinearEquiv hB U' X W₀ g ≫ q) hf
    _ = (p ≫ tensorRightFactorMap hB W₀ d') ≫ q := congrArg (· ≫ q) hs
    _ = p ≫ tensorRightFactorMap hB W₀ d' ≫ q := Category.assoc _ _ _
    _ = p ≫ tensorRightFactorMap hB W₀ i.inv ≫ tensorRightFactorMap hB W₀ a :=
      congrArg (p ≫ ·) ht
    _ = _ := (Category.assoc _ _ _).symm

end TensorCoefficient

section CompactRestriction

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hB : AlgebraicPointsSeparate B)

private def restrictCompactTrivialIso :
    trivialCoefficientsFunctor.{u} P ⋙ restrictCompactFunctor r ≅ trivialCoefficientsFunctor.{u} Q :=
  NatIso.ofComponents (fun W ↦ by
    refine isoOfLinearEquiv (LinearEquiv.refl ℂ W) ⟨fun _ _ ↦ rfl, ?_⟩
    symm
    apply colinear_of_algebraicPoints hB
    intro p w
    change atPoint p (restrictCompact r (trivialCoefficients P W)).coaction w =
      atPoint p (trivialCoefficients Q W).coaction w
    exact (restrictCompact_atPoint r (trivialCoefficients P W) p (show W from w)).trans
      ((trivialCoefficients_atPoint P _ W w).trans (trivialCoefficients_atPoint Q p W w).symm))
    (fun _ ↦ hom_ext rfl)

/-- Compact restriction preserves arbitrary trivial coefficient modules. -/
def restrictCompactTrivialNatIso :
    trivialCoefficientsFunctor.{u} P ⋙ restrictCompactFunctor r ≅ trivialCoefficientsFunctor.{u} Q :=
  restrictCompactTrivialIso r hB

end CompactRestriction

end ClassicalFPP.Representations
