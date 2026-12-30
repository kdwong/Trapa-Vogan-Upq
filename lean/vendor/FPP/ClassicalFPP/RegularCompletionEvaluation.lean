import ClassicalFPP.RegularCompletionTranslation
import ClassicalFPP.BalancedTensorRegular

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {C U Y : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup Y] [Module ℂ Y]
  (c : TauCeti.Comodule ℂ C U) (e : TauCeti.Comodule ℂ C Y)
  (hC : AlgebraicPointsSeparate C)

theorem finiteDual_matrixCoefficient (φ : Module.Dual ℂ U) (u : U) :
    letI := c
    letI := finiteDual c hC
    matrixCoefficient (C := C) (Module.Dual.eval ℂ U u) φ =
      HopfAlgebra.antipode ℂ (matrixCoefficient (C := C) φ u) := by
  let _ := c
  let _ := finiteDual c hC
  apply hC
  intro p
  have h := matrixCoefficient_atPoint (c := finiteDual c hC)
    (toConv p) (Module.Dual.eval ℂ U u) φ
  rw [Module.Dual.eval_apply, finiteDual_atPoint] at h
  have h' := matrixCoefficient_atPoint (c := c) ((toConv p)⁻¹) φ u
  exact h.trans h'.symm


local notation "ev" => LinearEquiv.trans
  (TensorProduct.comm ℂ Y (Module.Dual ℂ U)) (dualTensorHomEquiv ℂ U Y)
local notation "s" => tensorCoaction (finiteDual c hC) e

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
theorem finiteDual_tensorAction_eval (f : WithConv (C →ₗ[ℂ] ℂ))
    (y : Y) (φ : Module.Dual ℂ U) (u : U) :
    letI := c
    letI := e
    letI := s
    (ev) (CompactHecke.comoduleAction (Y ⊗[ℂ] Module.Dual ℂ U) f (y ⊗ₜ[ℂ] φ)) u =
      CompactHecke.comoduleAction Y
        (CompactHecke.multiplyCoefficient f
          (HopfAlgebra.antipode ℂ (matrixCoefficient (C := C) φ u))) y := by
  let _ := c
  let _ := e
  let _ := s
  let b := HopfAlgebra.antipode ℂ (matrixCoefficient (C := C) φ u)
  let ε : Y ⊗[ℂ] Module.Dual ℂ U →ₗ[ℂ] Y :=
    (LinearMap.applyₗ (R := ℂ) u).comp (ev).toLinearMap
  have hm (p : C →ₐ[ℂ] ℂ) (z : Y ⊗[ℂ] C) :
      LinearMap.tensorComponent p.toLinearMap ((LinearMap.mul ℂ C b).lTensor Y z) =
        p b • LinearMap.tensorComponent p.toLinearMap z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw, smul_add]
    | tmul v a =>
      change p (b * a) • v = p b • (p a • v)
      rw [map_mul, mul_smul]
  have ht : ε.rTensor C ((s).coact (y ⊗ₜ[ℂ] φ)) =
      (LinearMap.mul ℂ C b).lTensor Y (e.coact y) := by
    apply tensor_eq_of_algebraicPoints hC
    intro p
    rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id, hm]
    change ε (atPoint p (s) (y ⊗ₜ[ℂ] φ)) = p b • atPoint p e y
    rw [atPoint_tensor]
    have hp : p b = atPoint p (finiteDual c hC) φ u := by
      have h := congrArg p (finiteDual_matrixCoefficient (c := c) (hC := hC) φ u)
      have h' := matrixCoefficient_atPoint (c := finiteDual c hC)
        (toConv p) (Module.Dual.eval ℂ U u) φ
      exact h.symm.trans h'
    change atPoint p (finiteDual c hC) φ u • atPoint p e y = p b • atPoint p e y
    rw [hp]
  have h := congrArg (LinearMap.tensorComponent f.ofConv) ht
  change ε (LinearMap.tensorComponent f.ofConv ((s).coact (y ⊗ₜ[ℂ] φ))) =
    LinearMap.tensorComponent (f.ofConv.comp (LinearMap.mul ℂ C b)) (e.coact y)
  simpa only [LinearMap.rTensor_def, LinearMap.lTensor_def,
    LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.id_apply] using h

end ClassicalFPP.RationalComodule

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




private theorem regularDensity_multiplyCoefficient (a b : C) :
    CompactHecke.multiplyCoefficient ((E) a : WithConv (C →ₗ[ℂ] ℂ))
        (HopfAlgebra.antipode ℂ b) = ((E) (a * b) : WithConv (C →ₗ[ℂ] ℂ)) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro z
  change ((E) a : WithConv (C →ₗ[ℂ] ℂ)) (HopfAlgebra.antipode ℂ b * z) =
    ((E) (a * b) : WithConv (C →ₗ[ℂ] ℂ)) z
  simp only [CompactHecke.regularDensityEquiv_apply,
    CompactHecke.normalizedDensityEquiv_apply]
  rw [show HopfAlgebra.antipode ℂ (a * b) =
      HopfAlgebra.antipode ℂ a * HopfAlgebra.antipode ℂ b from
    map_mul (HopfAlgebra.antipodeAlgHom ℂ C) a b, mul_assoc]

variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (X : Representations.{u} P)

local notation "Y" => CategoryTheory.Functor.obj
  (Representations.tensorRight (Representations.finiteDualModule hC T) hC) X
local notation "dX" => regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X
local notation "dY" => regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC (Y)
local notation "Θ" => regularCompletionTensorDualEquiv D hD hfin i₀ h₀ hP hC T X
local notation "I" => regularHomTensorDualEquiv T.coaction X.coaction hC


local notation "ev" => LinearEquiv.trans
  (TensorProduct.comm ℂ X.V (Module.Dual ℂ T.V)) (dualTensorHomEquiv ℂ T.V X.V)

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse completion comparison is multiplication by a matrix coefficient
when evaluated on a compact density. -/
theorem regularCompletionTensorDualEquiv_symm_tmul_eval
    (F : RegularCompletion D hD hfin hP X) (φ : Module.Dual ℂ T.V) (a : C) (u : T.V) :
    letI := T.coaction
    (ev) (((Θ).symm (F ⊗ₜ[ℂ] φ)).val (compactInclusion D hD hfin P hP ((E) a))) u =
      F.val (compactInclusion D hD hfin P hP ((E) (a * matrixCoefficient (C := C) φ u))) := by
  let _ := cr
  let _ := X.coaction
  let _ := Representations.coaction (Y)
  let _ := T.coaction
  have h := regularCompletionTensorDualEquiv_symm_coordinate_tmul
    D hD hfin i₀ h₀ hP hC T X F φ
  have he := regularCompletionCoordinateHomEquiv_apply D hD hfin i₀ h₀ hP hC (Y)
    ((Θ).symm (F ⊗ₜ[ℂ] φ)) a
  letI := tensorCoaction (finiteDual T.coaction hC) X.coaction
  have h₁ := congrArg (fun J : linearIntertwiners (cr) (tensorCoaction (finiteDual T.coaction hC) X.coaction) ↦
    (ev) (J.toLinearMap a) u) h
  have h₂ := regularHomTensorDualEquiv_symm_tmul_eval T.coaction X.coaction hC
    ((dX) F) φ a u
  have h₃ := regularCompletionCoordinateHomEquiv_apply D hD hfin i₀ h₀ hP hC X F
    (a * matrixCoefficient (C := C) φ u)
  exact (congrArg (fun y : Langlands.HarishChandra.GK.V (Y) ↦ (ev) y u) he).symm.trans
    (h₁.trans (h₂.trans h₃))



local notation "regX" => BalancedTensor.regularMap (action D hD hfin hP X)
local notation "regY" => BalancedTensor.regularMap (action D hD hfin hP (Y))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- On ordinary module vectors, the inverse tensor comparison is the regular
embedding of their elementary tensor. -/
theorem regularCompletionTensorDualEquiv_symm_regularMap_tmul
    (x : X.V) (φ : Module.Dual ℂ T.V) :
    (Θ).symm ((regX) x ⊗ₜ[ℂ] φ) = (regY) (x ⊗ₜ[ℂ] φ) := by
  let _ := cr
  let _ := X.coaction
  let _ := Representations.coaction (Y)
  let _ := T.coaction
  apply (dY).injective
  apply Hom.ext
  intro a
  have hv : ((Θ).symm ((regX) x ⊗ₜ[ℂ] φ)).val
      (compactInclusion D hD hfin P hP ((E) a)) =
      ((regY) (x ⊗ₜ[ℂ] φ)).val (compactInclusion D hD hfin P hP ((E) a)) := by
    apply (ev).injective
    ext u
    have h₁ := regularCompletionTensorDualEquiv_symm_tmul_eval
      D hD hfin i₀ h₀ hP hC T X ((regX) x) φ a u
    have hc : ((regX) x).val
        (compactInclusion D hD hfin P hP ((E) (a * matrixCoefficient (C := C) φ u))) =
        CompactHecke.comoduleAction X.V
          ((E) (a * matrixCoefficient (C := C) φ u) : WithConv (C →ₗ[ℂ] ℂ)) x :=
      pairAction_compact_apply D hD hfin hP X _ x
    have hy : ((regY) (x ⊗ₜ[ℂ] φ)).val
        (compactInclusion D hD hfin P hP ((E) a)) =
        CompactHecke.comoduleAction (Langlands.HarishChandra.GK.V (Y))
          ((E) a : WithConv (C →ₗ[ℂ] ℂ)) (x ⊗ₜ[ℂ] φ) :=
      pairAction_compact_apply D hD hfin hP (Y) _ (x ⊗ₜ[ℂ] φ)
    have ht := finiteDual_tensorAction_eval (c := T.coaction) (e := X.coaction) (hC := hC)
      ((E) a : WithConv (C →ₗ[ℂ] ℂ)) x φ u
    have hcoef := regularDensity_multiplyCoefficient D hD hfin i₀ h₀ a
      (matrixCoefficient (C := C) φ u)
    have ht' : (ev) (CompactHecke.comoduleAction (Langlands.HarishChandra.GK.V (Y))
        ((E) a : WithConv (C →ₗ[ℂ] ℂ)) (x ⊗ₜ[ℂ] φ)) u =
        CompactHecke.comoduleAction X.V
          ((E) (a * matrixCoefficient (C := C) φ u) : WithConv (C →ₗ[ℂ] ℂ)) x :=
      (congrArg (fun d : TauCeti.Comodule ℂ C (Langlands.HarishChandra.GK.V (Y)) ↦
        letI := d
        (ev) (CompactHecke.comoduleAction (Langlands.HarishChandra.GK.V (Y))
          ((E) a : WithConv (C →ₗ[ℂ] ℂ)) (x ⊗ₜ[ℂ] φ)) u) (regularTensor_coaction hC T X)).trans
        (ht.trans (congrArg (fun f ↦ CompactHecke.comoduleAction X.V f x) hcoef))
    exact h₁.trans (hc.trans (ht'.symm.trans
      (congrArg (fun v : Langlands.HarishChandra.GK.V (Y) ↦ (ev) v u) hy.symm)))
  exact (regularCompletionCoordinateHomEquiv_apply D hD hfin i₀ h₀ hP hC (Y)
    ((Θ).symm ((regX) x ⊗ₜ[ℂ] φ)) a).trans
    (hv.trans (regularCompletionCoordinateHomEquiv_apply D hD hfin i₀ h₀ hP hC (Y)
      ((regY) (x ⊗ₜ[ℂ] φ)) a).symm)

end ClassicalFPP.PairHecke
