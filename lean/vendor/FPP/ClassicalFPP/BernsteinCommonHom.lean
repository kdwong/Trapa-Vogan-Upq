import ClassicalFPP.BernsteinFunctor
import ClassicalFPP.PairCompactLocalUnit
import ClassicalFPP.PairRestrictionAction
import ClassicalFPP.BalancedTensorRegular

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

private def heckeHomLinearEquiv {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation]
    (D : ι → TauCeti.Subcoalgebra ℂ C)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule)) (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (X Y : Representations.{u} P)
    (a : algebra D hD hDfin P hP →ₙₐ[ℂ] Module.End ℂ X.V)
    (b : algebra D hD hDfin P hP →ₙₐ[ℂ] Module.End ℂ Y.V)
    (ha : action D hD hDfin hP X = a) (hb : action D hD hDfin hP Y = b) :
    (X ⟶ Y) ≃ₗ[ℂ] BalancedTensor.intertwiners a b where
  toFun f := ⟨Representations.linearMap f, by
    rw [← ha, ← hb]
    exact action_intertwines D hD hDfin hP X _ (Representations.morphism_intertwines f)⟩
  invFun f := Representations.ofMap f.val ((action_intertwines_iff D hD hDfin hP f.val).mp
    (by intro k x; rw [ha, hb]; exact f.property k x))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (Y : Representations.{u} P) (hY : HasCommonCompactUnit D hD hDfin hP Y) (X : Representations.{u} Q)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "rightAct" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "π" => action D hD hDfin hP
local notation "π₀" => action S hS hSfin hQ
local notation "Y₀" => Representations.restrictCompact r Y
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "L" => NonUnitalAlgHom.lmul ℂ ℋ
local notation "H" => BalancedTensor.intertwiners L (π Y)
local notation "unitAt" => fun s : Finset ι ↦
  tensorQuotient D hD hDfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD s)
local notation "hcomm" => fun a b y ↦ Eq.symm (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ b a y)
local notation "hright" => restrictionRightLinear_mul D hD hDfin S hS hSfin r hP hQ
local notation "Act" => BalancedTensor.homAction rightAct L (π Y) hcomm hright

set_option maxHeartbeats 80000 in
private def regularTargetHomEquiv :
    BalancedTensor.intertwiners (π₀ X) (π₀ Y₀) ≃ₗ[ℂ] BalancedTensor.intertwiners (π₀ X) Act := by
  have hrightUnit (k : ℋ) : ∃ s, ∀ t, s ⊆ t → k * unitAt t = k := by
    let u : UniversalEnvelopingAlgebra ℂ g := 1
    obtain ⟨s, hs⟩ := rightEnvelopingQuotient_eq_mul D hD hDfin P hP u k
    exact ⟨s, fun t ht ↦ (hs t ht).symm.trans (rightEnvelopingQuotient_one D hD hDfin P hP k)⟩
  let F : Y.V ≃ₗ[ℂ] H := BalancedTensor.regularHomEquiv (π Y) (fun s ↦ unitAt s) hrightUnit hY
  refine BalancedTensor.intertwinerPostcomp (R := ℋ₀) (X := X.V) (Y := Y.V) (Z := H)
    (π₀ X) (π₀ Y₀) Act F (fun a y ↦ ?_)
  exact Subtype.ext (LinearMap.ext (fun k ↦
    restrictionRightLinear_acts D hD hDfin S hS hSfin r hP hQ Y a k y))

private def bernsteinPureVector (k : ℋ) (x : X.V) : ((Ind).obj X).V := by
  change bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X
  exact bernsteinTmul D hD hDfin S hS hSfin r hP hQ X k x

local notation "mk" => bernsteinPureVector D hD hDfin S hS hSfin r hP hQ

set_option maxHeartbeats 80000 in
/-- A common compact unit on the target gives Bernstein reciprocity with ordinary restriction. -/
def bernsteinHomEquivOfCommonUnit : ((Ind).obj X ⟶ Y) ≃ₗ[ℂ] (X ⟶ Y₀) := by
  let a := bernsteinAction D hD hDfin S hS hSfin r hP hQ X
  have h : π ((Ind).obj X) = a :=
    recoverGKModule_action (V := bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X)
      D hD hDfin hP a (bernstein_localUnit D hD hDfin S hS hSfin r hP hQ X)
  let outward := heckeHomLinearEquiv D hD hDfin hP ((Ind).obj X) Y a _ h rfl
  let inward := heckeHomLinearEquiv S hS hSfin hQ X Y₀ _ _ rfl rfl
  let LX : ℋ₀ →ₗ[ℂ] Module.End ℂ X.V :=
    { toFun := π₀ X, map_add' := map_add (π₀ X), map_smul' := map_smul (π₀ X) }
  let curry := BalancedTensor.tensorHomEquiv rightAct LX L (π Y) hcomm hright
  let e := regularTargetHomEquiv D hD hDfin S hS hSfin r hP hQ Y hY X
  exact outward.trans (curry.trans (e.symm.trans inward.symm))

local notation "β" => bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ Y hY

set_option maxHeartbeats 80000 in
theorem bernsteinHomEquivOfCommonUnit_apply (f : (Ind).obj X ⟶ Y) (x : X.V) (k : ℋ) :
    π Y k (Representations.linearMap (β X f) x) = Representations.linearMap f (mk X k x) := by
  let a := bernsteinAction D hD hDfin S hS hSfin r hP hQ X
  have h : π ((Ind).obj X) = a :=
    recoverGKModule_action (V := bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X)
      D hD hDfin hP a (bernstein_localUnit D hD hDfin S hS hSfin r hP hQ X)
  let LX : ℋ₀ →ₗ[ℂ] Module.End ℂ X.V :=
    { toFun := π₀ X, map_add' := map_add (π₀ X), map_smul' := map_smul (π₀ X) }
  let g : BalancedTensor.intertwiners (π₀ X) Act :=
    BalancedTensor.tensorHomEquiv rightAct LX L (π Y) hcomm hright
      (heckeHomLinearEquiv D hD hDfin hP ((Ind).obj X) Y a _ h rfl f)
  let e := regularTargetHomEquiv D hD hDfin S hS hSfin r hP hQ Y hY X
  exact congrArg (fun F : BalancedTensor.intertwiners (π₀ X) Act ↦ (F.val x).val k)
    (e.apply_symm_apply g)

theorem bernsteinHomEquivOfCommonUnit_precomp {X' : Representations.{u} Q} (a : X' ⟶ X) (f : (Ind).obj X ⟶ Y) :
    β X' ((Ind).map a ≫ f) = a ≫ β X f := by
  apply Representations.hom_ext
  apply LinearMap.ext
  intro x
  let s := hY.choose
  have hs := hY.choose_spec
  let k := unitAt s
  have h : π Y k (Representations.linearMap (β X' ((Ind).map a ≫ f)) x) =
      π Y k (Representations.linearMap (β X f) (Representations.linearMap a x)) := by
    rw [bernsteinHomEquivOfCommonUnit_apply, bernsteinHomEquivOfCommonUnit_apply]
    exact congrArg (Representations.linearMap f) (bernsteinMap_tmul D hD hDfin S hS hSfin r hP hQ X'
      (Representations.linearMap a) (Representations.morphism_intertwines a) k x)
  exact (hs _).symm.trans (h.trans (hs _))

theorem bernsteinHomEquivOfCommonUnit_postcomp {Y' : Representations.{u} P}
    (hY' : HasCommonCompactUnit D hD hDfin hP Y')
    (f : (Ind).obj X ⟶ Y) (g : Y ⟶ Y') :
    bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ Y' hY' X (f ≫ g) =
      β X f ≫ (Representations.restrictCompactFunctor r).map g := by
  apply Representations.hom_ext
  apply LinearMap.ext
  intro x
  let s := hY'.choose
  have hs := hY'.choose_spec
  let k := unitAt s
  let y := Representations.linearMap (β X f) x
  have hleft := bernsteinHomEquivOfCommonUnit_apply D hD hDfin S hS hSfin r hP hQ
    Y' hY' X (f ≫ g) x k
  have hβ := bernsteinHomEquivOfCommonUnit_apply D hD hDfin S hS hSfin r hP hQ Y hY X f x k
  have heq : Representations.linearMap g (π Y k y) = π Y' k (Representations.linearMap g y) :=
    action_intertwines D hD hDfin hP Y (Representations.linearMap g) (Representations.morphism_intertwines g) k y
  exact (hs _).symm.trans (hleft.trans
    ((congrArg (Representations.linearMap g) hβ.symm).trans (heq.trans (hs _))))


end ClassicalFPP.PairHecke
