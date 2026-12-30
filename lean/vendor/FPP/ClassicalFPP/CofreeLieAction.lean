import ClassicalFPP.RationalPoints
import ClassicalFPP.EnvelopingActionCoaction
import ClassicalFPP.RationalCofreeTensor
import ClassicalFPP.AlgebraicCohomology

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.CofreeLieAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g V : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ B g)
  (hd : EnvelopingCoaction.PreservesBracket d) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "T" => V ⊗[ℂ] B
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- Extend the given Lie action along the adjoint coaction on the enveloping algebra. -/
def action : g →ₗ⁅ℂ⁆ Module.End ℂ T :=
  ((EnvelopingCoaction.extendAction (B := B) (UniversalEnvelopingAlgebra.lift ℂ σ)).comp
    (EnvelopingCoaction.algebraMap d hd)).toLieHom.comp ι

theorem action_apply (x : g) (v : T) :
    action d hd σ x v = (TensorProduct.lift σ.toLinearMap).rTensor B
      (tensorCombine (d.coact x ⊗ₜ[ℂ] v)) := by
  let i := (ι : g →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ g).toLinearMap
  let r := UniversalEnvelopingAlgebra.lift ℂ σ
  let f := TensorProduct.lift r.toLinearMap
  let m := i.rTensor V
  have he : f.comp m = TensorProduct.lift σ.toLinearMap := by
    apply TensorProduct.ext'
    intro y z
    exact LinearMap.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply ℂ σ y) z
  change EnvelopingCoaction.extendAction r (EnvelopingCoaction.algebraMap d hd (ι x)) v = _
  rw [EnvelopingCoaction.algebraMap_ι, EnvelopingCoaction.extendAction_eq_combine]
  have h := LinearMap.congr_fun (tensorCombine_natural (C := B) i
    (LinearMap.id : V →ₗ[ℂ] V)) (d.coact x ⊗ₜ[ℂ] v)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, ← LinearMap.rTensor_def,
    LinearMap.rTensor_id_apply] at h
  rw [← h, ← LinearMap.rTensor_comp_apply]
  change (f.comp m).rTensor B _ = _
  rw [he]

/-- The scalar extension of a Lie action is covariant for the cofree coaction. -/
theorem covariance :
    letI := d
    letI := cofree (B := B) (H := V)
    letI := tensor ℂ B g T
    ∃ f : Hom ℂ B (g ⊗[ℂ] T) T, f.toLinearMap = TensorProduct.lift (action d hd σ).toLinearMap := by
  let _ := d
  let _ := cofree (B := B) (H := V)
  let _ := cofree (B := B) (H := g)
  let _ := tensor ℂ B g T
  let _ := tensor ℂ B (g ⊗[ℂ] B) T
  let f := cofreeBilinear (B := B) (TensorProduct.lift σ.toLinearMap)
  let i := cofreeLift (B := B) (LinearMap.id : g →ₗ[ℂ] g)
  refine ⟨f.comp (Hom.tensorMap i (Hom.id ℂ B T)), ?_⟩
  apply TensorProduct.ext'
  intro x v
  change f.toLinearMap (((LinearMap.id : g →ₗ[ℂ] g).rTensor B) (d.coact x) ⊗ₜ[ℂ] v) =
    action d hd σ x v
  rw [cofreeBilinear_toLinearMap, LinearMap.comp_apply, LinearMap.rTensor_id_apply, action_apply]

/-- Evaluation at a point is compatible with the adjoint action and the cofree Lie action. -/
theorem action_atPoint (p : B →ₐ[ℂ] ℂ) (x : g) (t : T) :
    atPoint p (cofree (B := B) (H := V)) (action d hd σ x t) =
      action d hd σ (atPoint p d x) (atPoint p (cofree (B := B) (H := V)) t) := by
  let _ := d
  let C := cofree (B := B) (H := V)
  let _ := C
  let _ := tensor ℂ B g T
  obtain ⟨F, hF⟩ := covariance d hd σ
  have h := atPoint_natural p F.toLinearMap F.map_coact (x ⊗ₜ[ℂ] t)
  rw [hF, TensorProduct.lift.tmul, atPoint_tensor p d C x t, TensorProduct.lift.tmul] at h
  exact h

theorem counit_intertwines (x : g) (v : T) :
    cofreeCounit (action d hd σ x v) = σ x (cofreeCounit v) := by
  let _ := d
  let f := TensorProduct.lift σ.toLinearMap
  rw [action_apply]
  conv_rhs => rw [← (counit_component (B := B) x)]
  change cofreeCounit (f.rTensor B (tensorCombine (d.coact x ⊗ₜ[ℂ] v))) =
    σ (cofreeCounit (d.coact x)) (cofreeCounit v)
  generalize d.coact x = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u z hu hz =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hu, hz]
  | tmul y b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add u z hu hz => simp only [TensorProduct.tmul_add, map_add, hu, hz]
    | tmul w c =>
      simp [f, cofreeCounit, LinearMap.tensorComponent_tmul, ← Bialgebra.counitAlgHom_apply,
        smul_smul, mul_comm]

variable {P : GKCoordinates B g} [P.Presentation] (Y : Representations P) (f : Y.V →ₗ[ℂ] V)

theorem lift_intertwines (hd : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hf : ∀ x y, f (Y.action x y) = σ x (f y)) (x : g) (y : Y.V) :
    letI := Y.coaction
    letI := cofree (B := B) (H := V)
    cofreeLift (B := B) f (Y.action x y) =
      action P.adjoint hd σ x (cofreeLift (B := B) f y) := by
  let _ := P.adjoint
  let _ := Y.coaction
  let _ := tensor ℂ B g Y.V
  let A := TensorProduct.lift Y.action.toLinearMap
  let S := TensorProduct.lift σ.toLinearMap
  let m := f.lTensor g
  have hAS : f.comp A = S.comp m := TensorProduct.ext' hf
  obtain ⟨F, hF⟩ := Y.covariance
  have hcov := F.map_coact_apply (x ⊗ₜ[ℂ] y)
  change F.toLinearMap.rTensor B ((tensor ℂ B g Y.V).coact (x ⊗ₜ[ℂ] y)) =
    Y.coact (F.toLinearMap (x ⊗ₜ[ℂ] y)) at hcov
  rw [hF, tensor_coact, tensorCoact_tmul, TensorProduct.lift.tmul] at hcov
  rw [action_apply]
  change f.rTensor B (Y.coact (Y.action x y)) =
    S.rTensor B (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] f.rTensor B (Y.coact y)))
  change A.rTensor B (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] Y.coact y)) =
    Y.coact (Y.action x y) at hcov
  rw [← hcov, ← LinearMap.rTensor_comp_apply, hAS, LinearMap.rTensor_comp_apply]
  have h := LinearMap.congr_fun (tensorCombine_natural (C := B) (LinearMap.id : g →ₗ[ℂ] g) f)
    (P.adjoint.coact x ⊗ₜ[ℂ] Y.coact y)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, ← LinearMap.rTensor_def,
    LinearMap.rTensor_id_apply] at h
  change m.rTensor B _ = _ at h
  exact congrArg (S.rTensor B) h

end ClassicalFPP.CofreeLieAction
