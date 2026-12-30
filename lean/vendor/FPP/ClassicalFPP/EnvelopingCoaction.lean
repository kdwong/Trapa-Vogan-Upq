import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.EnvelopingCoaction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "aMap" => Algebra.TensorProduct.map

private abbrev inclusion (g : Type*) [LieRing g] [LieAlgebra ℂ g] : g →ₗ[ℂ] U g :=
  (ι : g →ₗ⁅ℂ⁆ U g).toLinearMap

private abbrev bracket (g : Type*) [LieRing g] [LieAlgebra ℂ g] : g ⊗[ℂ] g →ₗ[ℂ] g :=
  TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap

/-- Compatibility of the rational coaction with the Lie bracket. -/
def PreservesBracket (d : TauCeti.Comodule ℂ B g) : Prop :=
  ∀ x y, d.coact ⁅x, y⁆ = (bracket g).rTensor B (TauCeti.Comodule.tensorCombine
    (d.coact x ⊗ₜ[ℂ] d.coact y))

private theorem tensor_bracket (x y : g ⊗[ℂ] B) :
    (inclusion g).rTensor B ((bracket g).rTensor B (TauCeti.Comodule.tensorCombine
      (x ⊗ₜ[ℂ] y))) =
      ⁅(inclusion g).rTensor B x, (inclusion g).rTensor B y⁆ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, hx, hz, add_lie]
  | tmul a r =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz, lie_add]
    | tmul b s =>
      simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, LinearMap.rTensor_tmul]
      change ι ⁅a, b⁆ ⊗ₜ[ℂ] (r * s) = ⁅ι a ⊗ₜ[ℂ] r, ι b ⊗ₜ[ℂ] s⁆
      rw [LieHom.map_lie]
      simp only [Ring.lie_def, TensorProduct.sub_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm r s]

variable (d : TauCeti.Comodule ℂ B g) (hd : PreservesBracket d)

private def generator : g →ₗ⁅ℂ⁆ (U g ⊗[ℂ] B) where
  toLinearMap := ((inclusion g).rTensor B).comp d.coact
  map_lie' := by
    intro x y
    change (inclusion g).rTensor B (d.coact ⁅x, y⁆) = ⁅(inclusion g).rTensor B (d.coact x),
      (inclusion g).rTensor B (d.coact y)⁆
    rw [hd x y]
    exact tensor_bracket _ _

/-- The adjoint coaction extends multiplicatively to the enveloping algebra. -/
def algebraMap : U g →ₐ[ℂ] (U g ⊗[ℂ] B) :=
  UniversalEnvelopingAlgebra.lift ℂ (generator d hd)

@[simp] theorem algebraMap_ι (x : g) :
    algebraMap d hd (ι x) = (inclusion g).rTensor B (d.coact x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x

theorem algebraMap_comp_ι :
    (algebraMap d hd).toLinearMap.comp (inclusion g) =
      ((inclusion g).rTensor B).comp d.coact :=
  LinearMap.ext (algebraMap_ι d hd)

variable {C : Type*} [Ring C] [Algebra ℂ C]

/-- Algebra maps out of an enveloping algebra are determined on Lie generators. -/
theorem algHom_ext_ι {F G : U g →ₐ[ℂ] C} (h : ∀ x : g, F (ι x) = G (ι x)) : F = G := by
  apply UniversalEnvelopingAlgebra.hom_ext
  exact LieHom.ext h

/-- The multiplicative extension satisfies the rational coaction identities. -/
@[implicit_reducible] def comodule : TauCeti.Comodule ℂ B (U g) where
  coact := (algebraMap d hd).toLinearMap
  coassoc := by
    let D := algebraMap d hd
    let E := AlgHom.id ℂ B
    let F := AlgHom.id ℂ (U g)
    let Δ := Bialgebra.comulAlgHom ℂ B
    let A := Algebra.TensorProduct.assoc ℂ ℂ ℂ (U g) B B
    have hh : A.toAlgHom.comp ((aMap D E).comp D) = (aMap F Δ).comp D := by
      apply algHom_ext_ι
      intro x
      let i := (inclusion g)
      change TensorProduct.assoc ℂ (U g) B B (D.toLinearMap.rTensor B (D (ι x))) =
        (Coalgebra.comul.lTensor (U g)) (D (ι x))
      rw [algebraMap_ι, ← LinearMap.rTensor_comp_apply, algebraMap_comp_ι,
        LinearMap.rTensor_comp_apply]
      have ea := (TensorProduct.map_map_assoc i (LinearMap.id : B →ₗ[ℂ] B) LinearMap.id
        (d.coact.rTensor B (d.coact x))).symm
      simp only [← LinearMap.rTensor_def, LinearMap.rTensor_id] at ea
      rw [ea]
      let _ := d
      rw [TauCeti.Comodule.coassoc_apply]
      exact LinearMap.congr_fun
        ((LinearMap.rTensor_comp_lTensor g i Coalgebra.comul).trans
          (LinearMap.lTensor_comp_rTensor g i Coalgebra.comul).symm) (d.coact x)
    exact congrArg AlgHom.toLinearMap hh
  lTensor_counit_comp_coact := by
    let D := algebraMap d hd
    let F := AlgHom.id ℂ (U g)
    let ε := Bialgebra.counitAlgHom ℂ B
    let J : U g →ₐ[ℂ] U g ⊗[ℂ] ℂ := Algebra.TensorProduct.includeLeft
    have hh : (aMap F ε).comp D = J := by
      apply algHom_ext_ι
      intro x
      let i := (inclusion g)
      change (Coalgebra.counit.lTensor (U g)) (D (ι x)) = ι x ⊗ₜ[ℂ] (1 : ℂ)
      rw [algebraMap_ι]
      have h := LinearMap.congr_fun
        ((LinearMap.lTensor_comp_rTensor g i Coalgebra.counit).trans
          (LinearMap.rTensor_comp_lTensor g i Coalgebra.counit).symm) (d.coact x)
      change (Coalgebra.counit.lTensor (U g)) (i.rTensor B (d.coact x)) =
        i.rTensor ℂ (Coalgebra.counit.lTensor g (d.coact x)) at h
      let _ := d
      rw [TauCeti.Comodule.lTensor_counit_coact, LinearMap.rTensor_tmul] at h
      exact h
    exact congrArg AlgHom.toLinearMap hh

variable {g' : Type*} [LieRing g'] [LieAlgebra ℂ g']
  (d' : TauCeti.Comodule ℂ B g') (hd' : PreservesBracket d')

set_option backward.isDefEq.respectTransparency false in
/-- A colinear Lie homomorphism induces a colinear enveloping algebra map. -/
theorem natural (f : g →ₗ⁅ℂ⁆ g')
    (hf : (f.toLinearMap.rTensor B).comp d.coact = d'.coact.comp f.toLinearMap) :
    let u := TauCeti.UniversalEnvelopingAlgebra.map ℂ f
    (u.toLinearMap.rTensor B).comp (comodule d hd).coact =
      (comodule d' hd').coact.comp u.toLinearMap := by
  let u := TauCeti.UniversalEnvelopingAlgebra.map ℂ f
  have hh : (aMap u (AlgHom.id ℂ B)).comp (algebraMap d hd) =
      (algebraMap d' hd').comp u := by
    apply algHom_ext_ι
    intro x
    change u.toLinearMap.rTensor B (algebraMap d hd (ι x)) = algebraMap d' hd' (u (ι x))
    rw [algebraMap_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι, algebraMap_ι]
    have e : u.toLinearMap.comp (inclusion g) =
        (inclusion g').comp f.toLinearMap := by
      ext x
      exact TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ f x
    rw [← LinearMap.rTensor_comp_apply, e, LinearMap.rTensor_comp_apply]
    exact congrArg ((inclusion g').rTensor B) (LinearMap.congr_fun hf x)
  apply LinearMap.ext
  intro a
  change (u.toLinearMap.rTensor B) (algebraMap d hd a) = algebraMap d' hd' (u a)
  exact DFunLike.congr_fun hh a

end ClassicalFPP.EnvelopingCoaction
