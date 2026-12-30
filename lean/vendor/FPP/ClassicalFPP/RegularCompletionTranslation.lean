import ClassicalFPP.RegularCompletionTensor
import ClassicalFPP.RegularHomTranslation

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hC : AlgebraicPointsSeparate C)

local notation "ℋ" => algebra D hD hfin P hP
local notation "cr" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)
local notation "hr" => CompactHecke.compactRegularCoaction D hD hfin
local notation "E" => CompactHecke.regularDensityEquiv D hD hfin i₀ h₀


/-- The full convolution dual acts on regular completion by right multipliers. -/
noncomputable def regularCompletionCompactAction (X : Representations.{u} P) :
    WithConv (C →ₗ[ℂ] ℂ) →ₙₐ[ℂ] Module.End ℂ (RegularCompletion D hD hfin hP X) :=
  BalancedTensor.homAction (rightCompactQuotientLinear D hD hfin P hP)
    (NonUnitalAlgHom.lmul ℂ ℋ) (action D hD hfin hP X)
    (fun a f b ↦ (rightCompactQuotient_left D hD hfin P hP f a b).symm)
    (fun f k b ↦ (rightCompactQuotient_mul D hD hfin P hP f k b).symm)

/-- Compact point translation is evaluation of the full convolution action. -/
noncomputable def regularCompletionAtPoint (X : Representations.{u} P) (p : WithConv (C →ₐ[ℂ] ℂ)) :
    Module.End ℂ (RegularCompletion D hD hfin hP X) :=
  regularCompletionCompactAction D hD hfin hP X (toConv p.ofConv.toLinearMap)

@[simp] theorem regularCompletionAtPoint_apply (X : Representations.{u} P)
    (p : WithConv (C →ₐ[ℂ] ℂ)) (F : RegularCompletion D hD hfin hP X) (a : ℋ) :
    (regularCompletionAtPoint D hD hfin hP X p F).val a =
      F.val (rightCompactQuotient D hD hfin P hP (toConv p.ofConv.toLinearMap) a) := rfl

@[simp] theorem regularCompletionCoordinateHomEquiv_apply (X : Representations.{u} P)
    (F : RegularCompletion D hD hfin hP X) (a : C) :
    letI := cr
    letI := X.coaction
    regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X F a =
      F.val (compactInclusion D hD hfin P hP ((E) a)) := by
  let _ := cr
  let _ := X.coaction
  change (regularCompactRestrictionEquiv D hD hfin hP X F).val ((E) a) = _
  exact regularCompactRestrictionEquiv_apply D hD hfin hP X F ((E) a)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coordinate description identifies compact translation with
precomposition by left translation of regular functions. -/
theorem regularCompletionCoordinateHomEquiv_atPoint (X : Representations.{u} P)
    (p : WithConv (C →ₐ[ℂ] ℂ)) (F : RegularCompletion D hD hfin hP X) :
    letI := cr
    letI := X.coaction
    regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X
        (regularCompletionAtPoint D hD hfin hP X p F) =
      regularHomAtPoint X.coaction hC p
        (regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X F) := by
  let _ := cr
  let _ := X.coaction
  apply Hom.ext
  intro a
  change regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X
      (regularCompletionAtPoint D hD hfin hP X p F) a =
    regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X F (leftTranslation p a)
  have h : CompactHecke.rightMul D (toConv p.ofConv.toLinearMap) ((E) a) =
      (E) (leftTranslation p a) := by
    apply Subtype.ext
    exact (CompactHecke.regularDensityEquiv_rightPoint D hD hfin i₀ h₀ p a).symm
  have hi : rightCompactQuotient D hD hfin P hP (toConv p.ofConv.toLinearMap)
      (compactInclusion D hD hfin P hP ((E) a)) =
      compactInclusion D hD hfin P hP ((E) (leftTranslation p a)) := by
    rw [compactInclusion_apply, rightCompactQuotient_tmul, h]
    rfl
  exact (regularCompletionCoordinateHomEquiv_apply D hD hfin i₀ h₀ hP hC X
    (regularCompletionAtPoint D hD hfin hP X p F) a).trans
    ((congrArg F.val hi).trans
      (regularCompletionCoordinateHomEquiv_apply D hD hfin i₀ h₀ hP hC X F
        (leftTranslation p a)).symm)


variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (X : Representations.{u} P)

local notation "Y" => CategoryTheory.Functor.obj
  (Representations.tensorRight (Representations.finiteDualModule hC T) hC) X
local notation "dX" => regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X
local notation "dY" => regularTensorCoordinateEquiv D hD hfin i₀ h₀ hP hC T X
local notation "Θ" => regularCompletionTensorDualEquiv D hD hfin i₀ h₀ hP hC T X
local notation "I" => regularHomTensorDualEquiv T.coaction X.coaction hC

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of an elementary tensor under the inverse completion comparison. -/
theorem regularCompletionTensorDualEquiv_symm_coordinate_tmul
    (F : RegularCompletion D hD hfin hP X) (φ : Module.Dual ℂ T.V) :
    letI := cr
    letI := X.coaction
    letI := Representations.coaction (Y)
    (dY) ((Θ).symm (F ⊗ₜ[ℂ] φ)) = (I).symm ((dX) F ⊗ₜ[ℂ] φ) := by
  let _ := cr
  let _ := X.coaction
  let _ := Representations.coaction (Y)
  change (dY) ((dY).symm ((I).symm ((dX) F ⊗ₜ[ℂ] φ))) =
    (I).symm ((dX) F ⊗ₜ[ℂ] φ)
  exact (dY).apply_symm_apply _




set_option maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse tensor comparison for full regular completions
intertwines compact point actions. -/
theorem regularCompletionTensorDualEquiv_symm_atPoint (p : WithConv (C →ₐ[ℂ] ℂ))
    (z : RegularCompletion D hD hfin hP X ⊗[ℂ] Module.Dual ℂ T.V) :
    (Θ).symm (TensorProduct.map (regularCompletionAtPoint D hD hfin hP X p)
      (atPoint p.ofConv (finiteDual T.coaction hC)) z) =
      regularCompletionAtPoint D hD hfin hP (Y) p ((Θ).symm z) := by
  let _ := cr
  let _ := X.coaction
  let _ := Representations.coaction (Y)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul F φ =>
    refine (congrArg (Θ).symm (TensorProduct.map_tmul
      (regularCompletionAtPoint D hD hfin hP X p)
      (atPoint p.ofConv (finiteDual T.coaction hC)) F φ)).trans ?_
    apply (dY).injective
    let a := atPoint p.ofConv (finiteDual T.coaction hC)
    let A := regularCompletionAtPoint D hD hfin hP X p
    let s := tensorCoaction (finiteDual T.coaction hC) X.coaction
    have h₁ : (dY) ((Θ).symm (A F ⊗ₜ[ℂ] a φ)) =
        (I).symm ((dX) (A F) ⊗ₜ[ℂ] a φ) :=
      regularCompletionTensorDualEquiv_symm_coordinate_tmul D hD hfin i₀ h₀ hP hC T X _ _
    have h₂ : (dY) ((Θ).symm (F ⊗ₜ[ℂ] φ)) =
        (I).symm ((dX) F ⊗ₜ[ℂ] φ) :=
      regularCompletionTensorDualEquiv_symm_coordinate_tmul D hD hfin i₀ h₀ hP hC T X F φ
    have hd : (dX) (A F) = regularHomAtPoint X.coaction hC p ((dX) F) :=
      regularCompletionCoordinateHomEquiv_atPoint D hD hfin i₀ h₀ hP hC X p F
    have h₃ : (I).symm (regularHomAtPoint X.coaction hC p ((dX) F) ⊗ₜ[ℂ] a φ) =
        regularHomAtPoint s hC p ((I).symm ((dX) F ⊗ₜ[ℂ] φ)) := by
      have hg := regularHomTensorDualEquiv_symm_atPoint
        (e := X.coaction) (hC := hC) (c := T.coaction) p ((dX) F ⊗ₜ[ℂ] φ)
      have hm := TensorProduct.map_tmul (regularHomAtPoint X.coaction hC p)
        (atPoint p.ofConv (finiteDual T.coaction hC)) ((dX) F) φ
      exact (congrArg (I).symm hm).symm.trans hg
    have h₄ := congrArg (homAlongCoaction (rfl : (cr) = (cr)) (regularTensor_coaction hC T X))
      (regularCompletionCoordinateHomEquiv_atPoint D hD hfin i₀ h₀ hP hC (Y) p
        ((Θ).symm (F ⊗ₜ[ℂ] φ)))
    exact h₁.trans ((congrArg (fun b ↦ (I).symm (b ⊗ₜ[ℂ] a φ)) hd).trans
      (h₃.trans ((congrArg (regularHomAtPoint s hC p) h₂.symm).trans h₄.symm)))

end ClassicalFPP.PairHecke
