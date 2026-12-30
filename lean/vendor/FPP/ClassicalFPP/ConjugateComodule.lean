import ClassicalFPP.CoordinateConjugation
import ClassicalFPP.RestrictedDualCoefficients
import Mathlib.Algebra.Module.TransferInstance

noncomputable section

open scoped ComplexConjugate TensorProduct
open WithConv TauCeti.Comodule

namespace ClassicalFPP

/-- The complex conjugate of a complex vector space, with scalar action twisted by conjugation. -/
structure ConjugateSpace (V : Type*) where
  val : V

namespace ConjugateSpace

variable (V : Type*)

private def equiv : ConjugateSpace V ≃ V where
  toFun := ConjugateSpace.val
  invFun := ConjugateSpace.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

variable [AddCommGroup V] [Module ℂ V]

instance : AddCommGroup (ConjugateSpace V) := (equiv V).addCommGroup
instance : Module ℂ (ConjugateSpace V) :=
  letI : Module ℂ V := Module.compHom V (starRingEnd ℂ)
  (equiv V).module ℂ

/-- The canonical conjugate-linear identification with the conjugate vector space. -/
def of : V ≃ₛₗ[starRingEnd ℂ] ConjugateSpace V where
  toEquiv := (equiv V).symm
  map_add' _ _ := rfl
  map_smul' a v := by
    change (⟨a • v⟩ : ConjugateSpace V) = ⟨conj (conj a) • v⟩
    rw [Complex.conj_conj]

end ConjugateSpace

namespace CoordinateConjugation

variable {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (γ : CoordinateConjugation B)

/-- Evaluation of a conjugated tensor is evaluation at the conjugated functional. -/
theorem tensorComponent_congr (e : V ≃ₛₗ[starRingEnd ℂ] W)
    (l : B →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] B) :
    LinearMap.tensorComponent l (TensorProduct.congr e γ.equiv t) =
      e (LinearMap.tensorComponent (γ.functional l) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul v b =>
    simp [LinearMap.tensorComponent_tmul, TensorProduct.congr_tmul, map_smulₛₗ]

end CoordinateConjugation

namespace RationalComodule

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  (γ : CoordinateConjugation B) (c : TauCeti.Comodule ℂ B V)

local notation "Vbar" => ConjugateSpace V
local notation "e" => ConjugateSpace.of V
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

/-- The conjugate of the coaction map, conjugating both the module and coordinate factors. -/
def conjugateCoactionMap : Vbar →ₗ[ℂ] Vbar ⊗[ℂ] B :=
  (TensorProduct.congr e γ.equiv).toLinearMap.comp (c.coact.comp (e).symm.toLinearMap)

local notation "J" => conjugateCoactionMap γ c

theorem conjugateCoactionMap_component (l : B →ₗ[ℂ] ℂ) (v : V) :
    LinearMap.tensorComponent l (J (e v)) =
      e (LinearMap.tensorComponent (γ.functional l) (c.coact v)) := by
  change LinearMap.tensorComponent l (TensorProduct.congr e γ.equiv (c.coact ((e).symm (e v)))) = _
  rw [(e).symm_apply_apply, γ.tensorComponent_congr]

private theorem cofree_component_translate (p q : Points) (t : Vbar ⊗[ℂ] B) :
    LinearMap.tensorComponent q.ofConv.toLinearMap
        (atPoint p.ofConv (cofree (B := B) (H := Vbar)) t) =
      LinearMap.tensorComponent (q * p).ofConv.toLinearMap t := by
  rw [← cofreeCounit_tensorComponent q.ofConv.toLinearMap]
  change cofreeCounit (atPoint q.ofConv (cofree (B := B) (H := Vbar))
    (atPoint p.ofConv (cofree (B := B) (H := Vbar)) t)) = _
  rw [← atPoint_convMul]
  exact cofreeCounit_tensorComponent (q * p).ofConv.toLinearMap t

variable (hB : AlgebraicPointsSeparate B)

include hB in
private theorem conjugateCoactionMap_cofree (v : Vbar) :
    (J).rTensor B (J v) = (cofree (B := B) (H := Vbar)).coact (J v) := by
  obtain ⟨v, rfl⟩ := (e).surjective v
  apply tensor_eq_of_algebraicPoints hB
  intro p
  rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
  apply tensor_eq_of_algebraicPoints hB
  intro q
  let p' : Points := toConv p
  let q' : Points := toConv q
  change LinearMap.tensorComponent q'.ofConv.toLinearMap
    (J (LinearMap.tensorComponent p'.ofConv.toLinearMap (J (e v)))) =
    LinearMap.tensorComponent q'.ofConv.toLinearMap
      (atPoint p'.ofConv (cofree (B := B) (H := Vbar)) (J (e v)))
  rw [cofree_component_translate, conjugateCoactionMap_component, γ.functional_point,
    conjugateCoactionMap_component, γ.functional_point, conjugateCoactionMap_component,
    γ.functional_point, γ.point_mul]
  exact congrArg e (atPoint_convMul c (γ.point q') (γ.point p') v).symm

/-- The conjugate comodule is defined over the same complex coordinate algebra. -/
@[instance_reducible]
def conjugateCoaction : TauCeti.Comodule ℂ B Vbar where
  coact := J
  coassoc := by
    apply LinearMap.ext
    intro v
    change TensorProduct.assoc ℂ Vbar B B ((J).rTensor B (J v)) =
      (Coalgebra.comul (R := ℂ)).lTensor Vbar (J v)
    rw [conjugateCoactionMap_cofree γ c hB, cofree_coact, LinearEquiv.apply_symm_apply]
  lTensor_counit_comp_coact := by
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := (e).surjective v
    apply (TensorProduct.rid ℂ Vbar).injective
    change LinearMap.tensorComponent (1 : Points).ofConv.toLinearMap (J (e v)) =
      (TensorProduct.rid ℂ Vbar) (e v ⊗ₜ[ℂ] (1 : ℂ))
    rw [TensorProduct.rid_tmul, one_smul, conjugateCoactionMap_component, γ.functional_point, γ.point_one]
    exact congrArg e (atPoint_convOne c v)

/-- At a complex point, the conjugate module acts by the original action at the conjugate point. -/
theorem conjugateCoaction_atPoint (p : Points) (v : V) :
    atPoint p.ofConv (conjugateCoaction γ c hB) (e v) = e (atPoint (γ.point p).ofConv c v) := by
  change LinearMap.tensorComponent p.ofConv.toLinearMap (J (e v)) = _
  rw [conjugateCoactionMap_component, γ.functional_point]
  rfl

end RationalComodule
end ClassicalFPP

