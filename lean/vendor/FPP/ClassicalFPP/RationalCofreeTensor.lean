import SharedGK.Modules.Basic
import ClassicalFPP.RationalCofree

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {B X Y Z : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

/-- Multiplying the two coefficient factors makes a bilinear map of the
cofree rational comodules from any complex bilinear map. -/
def cofreeBilinear (f : X ⊗[ℂ] Y →ₗ[ℂ] Z) :
    letI := cofree (B := B) (H := X)
    letI := cofree (B := B) (H := Y)
    letI := cofree (B := B) (H := Z)
    letI := tensor ℂ B (X ⊗[ℂ] B) (Y ⊗[ℂ] B)
    Hom ℂ B ((X ⊗[ℂ] B) ⊗[ℂ] (Y ⊗[ℂ] B)) (Z ⊗[ℂ] B) := by
  let _ := cofree (B := B) (H := X)
  let _ := cofree (B := B) (H := Y)
  let _ := cofree (B := B) (H := Z)
  let _ := tensor ℂ B (X ⊗[ℂ] B) (Y ⊗[ℂ] B)
  let F := (f.rTensor B).comp tensorCombine
  let a₁ := (TensorProduct.assoc ℂ X B B).symm
  let a₂ := (TensorProduct.assoc ℂ Y B B).symm
  let a₃ := (TensorProduct.assoc ℂ Z B B).symm
  have hexpand (x : X) (y : Y) (p q : B ⊗[ℂ] B) :
      F.rTensor B (tensorCombine (a₁ (x ⊗ₜ[ℂ] p) ⊗ₜ[ℂ] a₂ (y ⊗ₜ[ℂ] q))) =
        a₃ (f (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] (p * q)) := by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p r hp hr =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, add_mul, hp, hr]
    | tmul u v =>
      induction q using TensorProduct.induction_on with
      | zero => simp
      | add q r hq hr => simp only [TensorProduct.tmul_add, map_add, mul_add, hq, hr]
      | tmul s t => simp [F, a₁, a₂, a₃, Algebra.TensorProduct.tmul_mul_tmul]
  refine ⟨F, ?_⟩
  apply TensorProduct.ext'
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, hx, hz]
  | tmul x u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul y v =>
      change F.rTensor B ((tensor ℂ B (X ⊗[ℂ] B) (Y ⊗[ℂ] B)).coact
        ((x ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] v))) =
          (cofree (B := B) (H := Z)).coact (F ((x ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] v)))
      rw [tensor_coact, tensorCoact_tmul, cofree_coact, cofree_coact,
        LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hexpand, cofree_coact]
      change a₃ (f (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] (Coalgebra.comul u * Coalgebra.comul v)) =
        (TensorProduct.assoc ℂ Z B B).symm
          ((Coalgebra.comul (R := ℂ)).lTensor Z (f (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] (u * v)))
      rw [LinearMap.lTensor_tmul]
      simp only [a₃, ← Bialgebra.comulAlgHom_apply, map_mul]

theorem cofreeBilinear_toLinearMap (f : X ⊗[ℂ] Y →ₗ[ℂ] Z) :
    letI := cofree (B := B) (H := X)
    letI := cofree (B := B) (H := Y)
    letI := cofree (B := B) (H := Z)
    letI := tensor ℂ B (X ⊗[ℂ] B) (Y ⊗[ℂ] B)
    (cofreeBilinear (B := B) f).toLinearMap = (f.rTensor B).comp tensorCombine := rfl

end ClassicalFPP.RationalComodule

