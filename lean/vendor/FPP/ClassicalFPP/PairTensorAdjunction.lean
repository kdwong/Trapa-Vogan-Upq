import ClassicalFPP.PairFiniteDual
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

set_option allowUnsafeReducibility true in
attribute [local reducible] Langlands.HarishChandra.ofActions

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (hA : AlgebraicPointsSeparate A)

theorem tensorProduct_atPoint (X Y : Representations.{u} P) (p : A →ₐ[ℂ] ℂ) (x : X.V) (y : Y.V) :
    atPoint p (tensorProduct X Y hA).coaction (x ⊗ₜ[ℂ] y) =
      atPoint p X.coaction x ⊗ₜ[ℂ] atPoint p Y.coaction y := by
  rw [tensorProduct_coaction]
  exact atPoint_tensor p X.coaction Y.coaction x y

variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "Tᵛ" => finiteDualModule hA T
local notation "F" => tensorRight T hA
local notation "G" => tensorRight Tᵛ hA
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)

/-- Evaluation of a tensor with the finite contragredient. -/
def tensorDualEval (Y : Representations.{u} P) :
    ((G).obj Y).V ≃ₗ[ℂ] (T.V →ₗ[ℂ] Y.V) :=
  (TensorProduct.comm ℂ Y.V (Module.Dual ℂ T.V)).trans (dualTensorHomEquiv ℂ T.V Y.V)

local notation "E" => tensorDualEval hA T

theorem tensorDualEval_tmul (Y : Representations.{u} P) (y : Y.V) (f : Module.Dual ℂ T.V) (t : T.V) :
    E Y (y ⊗ₜ[ℂ] f) t = f t • y := by
  change dualTensorHom ℂ T.V Y.V (TensorProduct.comm ℂ _ _ (y ⊗ₜ[ℂ] f)) t = _
  rw [TensorProduct.comm_tmul, dualTensorHom_apply]

theorem tensorDualEval_action (Y : Representations.{u} P) (x : g) (z : ((G).obj Y).V) (t : T.V) :
    E Y (((G).obj Y).action x z) t = Y.action x (E Y z t) - E Y z (T.action x t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
    abel
  | tmul y f =>
    rw [tensorProduct_action_tmul Y Tᵛ hA x y f, map_add, LinearMap.add_apply]
    simp only [tensorDualEval_tmul hA T Y, finiteDualModule_action_apply hA T, map_smul, neg_smul, sub_eq_add_neg]

theorem tensorDualEval_atPoint (Y : Representations.{u} P) (p : Points)
    (z : ((G).obj Y).V) (t : T.V) :
    E Y (atPoint p.ofConv ((G).obj Y).coaction z) t =
      atPoint p.ofConv Y.coaction (E Y z (atPoint (p⁻¹).ofConv T.coaction t)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul y f =>
    change E Y (atPoint p.ofConv (tensorProduct Y Tᵛ hA).coaction (y ⊗ₜ[ℂ] f)) t = _
    rw [tensorProduct_atPoint hA Y Tᵛ p.ofConv y f]
    simp only [tensorDualEval_tmul hA T Y, finiteDualModule_atPoint hA T, map_smul]

/-- Evaluation commutes with a morphism of the coefficient module. -/
theorem tensorDualEval_map {Y Z : Representations.{u} P} (f : Y ⟶ Z)
    (z : ((G).obj Y).V) (t : T.V) :
    E Z (linearMap ((G).map f) z) t = linearMap f (E Y z t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul y φ =>
    change E Z (((linearMap f).rTensor (Module.Dual ℂ T.V)) (y ⊗ₜ[ℂ] φ)) t = _
    rw [LinearMap.rTensor_tmul, tensorDualEval_tmul hA T Z, tensorDualEval_tmul hA T Y, map_smul]

variable {X Y : Representations.{u} P}

private def transposeLinear (f : (F).obj X ⟶ Y) : X.V →ₗ[ℂ] ((G).obj Y).V :=
  (E Y).symm.toLinearMap.comp (TensorProduct.curry (linearMap f))

private theorem transposeLinear_eval (f : (F).obj X ⟶ Y) (v : X.V) (t : T.V) :
    E Y (transposeLinear hA T f v) t = linearMap f (v ⊗ₜ[ℂ] t) := by
  change E Y ((E Y).symm (TensorProduct.curry (linearMap f) v)) t = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private def tensorTranspose (f : (F).obj X ⟶ Y) : X ⟶ (G).obj Y := by
  let L := transposeLinear hA T f
  have hL (v : X.V) (t : T.V) : E Y (L v) t = linearMap f (v ⊗ₜ[ℂ] t) :=
    transposeLinear_eval hA T f v t
  refine ofMap L ⟨?_, ?_⟩
  · intro x v
    apply (E Y).injective
    apply LinearMap.ext
    intro t
    change E Y (L (X.action x v)) t = E Y (((G).obj Y).action x (L v)) t
    rw [hL, tensorDualEval_action, hL, hL, eq_sub_iff_add_eq, ← map_add]
    have e : ((F).obj X).action x (v ⊗ₜ[ℂ] t) = _ := tensorProduct_action_tmul X T hA x v t
    rw [← e]
    exact (morphism_intertwines f).1 x _
  · symm
    apply colinear_of_algebraicPoints hA
    intro p v
    let q : Points := toConv p
    apply (E Y).injective
    apply LinearMap.ext
    intro t
    change E Y (L (atPoint q.ofConv X.coaction v)) t =
      E Y (atPoint q.ofConv ((G).obj Y).coaction (L v)) t
    rw [hL, tensorDualEval_atPoint, hL]
    have e := atPoint_natural q.ofConv (linearMap f) (morphism_intertwines f).2.symm
      (v ⊗ₜ[ℂ] atPoint (q⁻¹).ofConv T.coaction t)
    change atPoint q.ofConv Y.coaction (linearMap f (v ⊗ₜ[ℂ] atPoint (q⁻¹).ofConv T.coaction t)) =
      linearMap f (atPoint q.ofConv (tensorProduct X T hA).coaction (v ⊗ₜ[ℂ] atPoint (q⁻¹).ofConv T.coaction t)) at e
    rw [tensorProduct_atPoint, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at e
    exact e.symm

private def tensorUntranspose (f : X ⟶ (G).obj Y) : (F).obj X ⟶ Y := by
  let L := TensorProduct.lift ((E Y).toLinearMap.comp (linearMap f))
  have hL (v : X.V) (t : T.V) : L (v ⊗ₜ[ℂ] t) = E Y (linearMap f v) t := rfl
  refine ofMap L ⟨?_, ?_⟩
  · intro x z
    have h : L.comp (((F).obj X).action x) = (Y.action x).comp L := by
      apply TensorProduct.ext'
      intro v t
      have hx : ((F).obj X).action x (v ⊗ₜ[ℂ] t) = _ := tensorProduct_action_tmul X T hA x v t
      simp only [LinearMap.comp_apply, hx, map_add, hL]
      have hx' : linearMap f (X.action x v) = ((G).obj Y).action x (linearMap f v) :=
        (morphism_intertwines f).1 x v
      rw [hx', tensorDualEval_action, sub_add_cancel]
    exact LinearMap.congr_fun h z
  · symm
    apply colinear_of_algebraicPoints hA
    intro p z
    let q : Points := toConv p
    have h : L.comp (atPoint q.ofConv ((F).obj X).coaction) = (atPoint q.ofConv Y.coaction).comp L := by
      apply TensorProduct.ext'
      intro v t
      change L (atPoint q.ofConv (tensorProduct X T hA).coaction (v ⊗ₜ[ℂ] t)) = _
      rw [tensorProduct_atPoint, hL]
      have e := atPoint_natural q.ofConv (linearMap f) (morphism_intertwines f).2.symm v
      rw [← e, tensorDualEval_atPoint, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
      rfl
    exact LinearMap.congr_fun h z

private def tensorDualHomEquiv (X Y : Representations.{u} P) : ((F).obj X ⟶ Y) ≃ (X ⟶ (G).obj Y) where
  toFun := tensorTranspose hA T
  invFun := tensorUntranspose hA T
  left_inv f := hom_ext (by
    apply TensorProduct.ext'
    exact transposeLinear_eval hA T f)
  right_inv f := hom_ext (by
    apply LinearMap.ext
    intro v
    apply (E Y).injective
    apply LinearMap.ext
    intro t
    exact transposeLinear_eval hA T (tensorUntranspose hA T f) v t)

/-- The tensor–Hom correspondence is complex linear on equivariant maps. -/
def tensorDualHomLinearEquiv (X Y : Representations.{u} P) :
    ((F).obj X ⟶ Y) ≃ₗ[ℂ] (X ⟶ (G).obj Y) where
  toEquiv := tensorDualHomEquiv hA T X Y
  map_add' f g := hom_ext (by
    apply LinearMap.ext
    intro v
    apply (E Y).injective
    apply LinearMap.ext
    intro t
    change E Y (transposeLinear hA T (f + g) v) t =
      E Y (transposeLinear hA T f v + transposeLinear hA T g v) t
    simp only [map_add, LinearMap.add_apply, transposeLinear_eval hA T (f + g),
      transposeLinear_eval hA T f, transposeLinear_eval hA T g, linearMap_add])
  map_smul' r f := hom_ext (by
    apply LinearMap.ext
    intro v
    apply (E Y).injective
    apply LinearMap.ext
    intro t
    change E Y (transposeLinear hA T (r • f) v) t = E Y (r • transposeLinear hA T f v) t
    simp only [map_smul, LinearMap.smul_apply, transposeLinear_eval hA T (r • f),
      transposeLinear_eval hA T f, linearMap_smul])

/-- Evaluating the transpose on an elementary tensor recovers the original map. -/
theorem tensorDualHomLinearEquiv_apply_eval (f : (F).obj X ⟶ Y) (v : X.V) (t : T.V) :
    E Y (linearMap (tensorDualHomLinearEquiv hA T X Y f) v) t =
      linearMap f (v ⊗ₜ[ℂ] t) :=
  transposeLinear_eval hA T f v t

theorem tensorDualHomLinearEquiv_precomp {X' X Y : Representations.{u} P} (a : X' ⟶ X) (f : (F).obj X ⟶ Y) :
    tensorDualHomLinearEquiv hA T X' Y ((F).map a ≫ f) =
      a ≫ tensorDualHomLinearEquiv hA T X Y f := by
  apply hom_ext
  apply LinearMap.ext
  intro v
  apply (E Y).injective
  apply LinearMap.ext
  intro t
  change E Y (transposeLinear hA T ((F).map a ≫ f) v) t =
    E Y (transposeLinear hA T f (linearMap a v)) t
  rw [transposeLinear_eval, transposeLinear_eval, linearMap_comp, LinearMap.comp_apply]
  change linearMap f (((linearMap a).rTensor T.V) (v ⊗ₜ[ℂ] t)) = _
  rw [LinearMap.rTensor_tmul]

/-- Tensoring with a finite-dimensional joint module is left adjoint to tensoring with its dual. -/
def tensorDualAdjunction : F ⊣ G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := tensorDualHomEquiv hA T
      homEquiv_naturality_left_symm := by
        intro X' X Y a f
        apply hom_ext
        apply TensorProduct.ext'
        intro v t
        change E Y (linearMap f (linearMap a v)) t =
          (TensorProduct.lift ((E Y).toLinearMap.comp (linearMap f)))
            (((linearMap a).rTensor T.V) (v ⊗ₜ[ℂ] t))
        rw [LinearMap.rTensor_tmul]
        rfl
      homEquiv_naturality_right := by
        intro X Y Z f a
        apply hom_ext
        apply LinearMap.ext
        intro v
        apply (E Z).injective
        apply LinearMap.ext
        intro t
        change E Z (transposeLinear hA T (f ≫ a) v) t =
          E Z (linearMap ((G).map a) (transposeLinear hA T f v)) t
        rw [tensorDualEval_map, transposeLinear_eval, transposeLinear_eval, linearMap_comp]
        rfl }

/-- Tensoring a projective joint module with a finite-dimensional joint module preserves projectivity. -/
theorem tensorRight_preservesProjectiveObjects : (F).PreservesProjectiveObjects := by
  let _ : (G).PreservesEpimorphisms :=
    ⟨fun f _ ↦ epi_of_surjective _ (LinearMap.rTensor_surjective _ (surjective_of_epi f))⟩
  exact Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms (tensorDualAdjunction hA T)

end ClassicalFPP.Representations
