import ClassicalFPP.ExteriorVolumeDuality
import ClassicalFPP.RationalPoints

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {B W : Type*} [CommRing B] [Bialgebra ℂ B] [AddCommGroup W] [Module ℂ W]

local notation "A" => ExteriorAlgebra ℂ W
local notation "j" => (ExteriorAlgebra.ι ℂ : W →ₗ[ℂ] A)

private theorem exterior_generator_anticommute (x y : W ⊗[ℂ] B) :
    (j).rTensor B x * (j).rTensor B y + (j).rTensor B y * (j).rTensor B x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz =>
    rw [map_add, add_mul, mul_add]
    calc
      _ = ((j).rTensor B x * (j).rTensor B y + (j).rTensor B y * (j).rTensor B x) +
          ((j).rTensor B z * (j).rTensor B y + (j).rTensor B y * (j).rTensor B z) := by abel
      _ = 0 := by rw [hx, hz, add_zero]
  | tmul v a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz =>
      rw [map_add, mul_add, add_mul]
      calc
        _ = ((j).rTensor B (v ⊗ₜ[ℂ] a) * (j).rTensor B y + (j).rTensor B y * (j).rTensor B (v ⊗ₜ[ℂ] a)) +
            ((j).rTensor B (v ⊗ₜ[ℂ] a) * (j).rTensor B z + (j).rTensor B z * (j).rTensor B (v ⊗ₜ[ℂ] a)) := by abel
        _ = 0 := by rw [hy, hz, add_zero]
    | tmul w b =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm b a, ← TensorProduct.add_tmul, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.zero_tmul]

variable (d : TauCeti.Comodule ℂ B W)

/-- The multiplicative extension of a coaction to the exterior algebra. -/
def exteriorAlgebraCoact : A →ₐ[ℂ] A ⊗[ℂ] B :=
  ExteriorAlgebra.lift ℂ ⟨((j).rTensor B).comp d.coact, fun w ↦ by
    change ((j).rTensor B (d.coact w)) * ((j).rTensor B (d.coact w)) = 0
    have e := exterior_generator_anticommute (d.coact w) (d.coact w)
    rw [← two_smul ℂ] at e
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)⟩

@[simp] theorem exteriorAlgebraCoact_ι (w : W) :
    exteriorAlgebraCoact d (j w) = (j).rTensor B (d.coact w) :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

private theorem exteriorAlgebraCoact_comp_ι :
    (exteriorAlgebraCoact d).toLinearMap.comp j = ((j).rTensor B).comp d.coact :=
  LinearMap.ext (exteriorAlgebraCoact_ι d)

/-- The exterior algebra carries the rational coaction extending the one on its generators. -/
@[implicit_reducible] def exteriorAlgebraComodule : TauCeti.Comodule ℂ B A where
  coact := (exteriorAlgebraCoact d).toLinearMap
  coassoc := by
    let D := exteriorAlgebraCoact d
    let Δ := Bialgebra.comulAlgHom ℂ B
    let T := Algebra.TensorProduct.assoc ℂ ℂ ℂ A B B
    have e : T.toAlgHom.comp ((Algebra.TensorProduct.map D (.id ℂ B)).comp D) =
        (Algebra.TensorProduct.map (.id ℂ A) Δ).comp D := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro w
      change TensorProduct.assoc ℂ A B B (D.toLinearMap.rTensor B (D (j w))) =
        Coalgebra.comul.lTensor A (D (j w))
      rw [exteriorAlgebraCoact_ι, ← LinearMap.rTensor_comp_apply, exteriorAlgebraCoact_comp_ι,
        LinearMap.rTensor_comp_apply]
      have e' := (TensorProduct.map_map_assoc j (LinearMap.id : B →ₗ[ℂ] B) LinearMap.id
        (d.coact.rTensor B (d.coact w))).symm
      simp only [← LinearMap.rTensor_def, LinearMap.rTensor_id] at e'
      rw [e']
      let _ := d
      rw [TauCeti.Comodule.coassoc_apply]
      exact LinearMap.congr_fun
        ((LinearMap.rTensor_comp_lTensor W j Coalgebra.comul).trans
          (LinearMap.lTensor_comp_rTensor W j Coalgebra.comul).symm) (d.coact w)
    exact congrArg AlgHom.toLinearMap e
  lTensor_counit_comp_coact := by
    let D := exteriorAlgebraCoact d
    let ε := Bialgebra.counitAlgHom ℂ B
    have e : (Algebra.TensorProduct.map (.id ℂ A) ε).comp D =
        (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] ℂ) := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro w
      change Coalgebra.counit.lTensor A (D (j w)) = j w ⊗ₜ[ℂ] (1 : ℂ)
      rw [exteriorAlgebraCoact_ι]
      have h := LinearMap.congr_fun
        ((LinearMap.lTensor_comp_rTensor W j Coalgebra.counit).trans
          (LinearMap.rTensor_comp_lTensor W j Coalgebra.counit).symm) (d.coact w)
      change Coalgebra.counit.lTensor A ((j).rTensor B (d.coact w)) =
        (j).rTensor ℂ (Coalgebra.counit.lTensor W (d.coact w)) at h
      let _ := d
      rw [TauCeti.Comodule.lTensor_counit_coact, LinearMap.rTensor_tmul] at h
      exact h
    exact congrArg AlgHom.toLinearMap e

end ClassicalFPP.RationalComodule
