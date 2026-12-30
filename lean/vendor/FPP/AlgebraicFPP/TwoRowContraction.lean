import AlgebraicFPP.HighestGradeContraction
import ClassicalFPP.SectionFiveTensorHighest

/-! Two-row dual contraction and reconstruction of a tensor. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace BilinearCoefficient
open HighestGrade SectionFive

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
local notation "L" => (U ⊗[ℂ] V) ⊗[ℂ] W

/-- The product of two linear forms. -/
def product (φ : Module.Dual ℂ U) (ψ : Module.Dual ℂ V) : Module.Dual ℂ (U ⊗[ℂ] V) :=
  TensorProduct.lift (φ.smulRight ψ)

@[simp] theorem product_tmul (φ : Module.Dual ℂ U) (ψ : Module.Dual ℂ V) (x : U) (y : V) :
    product φ ψ (x ⊗ₜ[ℂ] y) = φ x * ψ y := rfl

/-- The diagonal infinitesimal action on a tensor product. -/
def tensorAction (A : Module.End ℂ U) (B : Module.End ℂ V) : Module.End ℂ (U ⊗[ℂ] V) :=
  A.rTensor V + B.lTensor U

@[simp] theorem tensorAction_tmul (A : Module.End ℂ U) (B : Module.End ℂ V) (x : U) (y : V) :
    tensorAction A B (x ⊗ₜ[ℂ] y) = A x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] B y := rfl

/-- A linear functional evaluated after the diagonal action. -/
theorem contract_action (A : Module.End ℂ U) (B : Module.End ℂ V)
    (φ : Module.Dual ℂ U) (z : U ⊗[ℂ] V) :
    contract φ (tensorAction A B z) = B (contract φ z) + contract (φ.comp A) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [tensorAction_tmul,map_add,contract_tmul,map_smul,LinearMap.comp_apply]
    exact add_comm _ _
  | add x y hx hy =>
    simp only [map_add,hx,hy]
    abel

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]

/-- Pairing successively with the two dual factors agrees with
contraction against the product functional. -/
theorem contract_product (φ : Module.Dual ℂ U) (ψ : Module.Dual ℂ V) (z : L) :
    contract (product φ ψ) z =
      tensorDualHomLinearEquiv V W
        (tensorDualHomLinearEquiv U (V ⊗[ℂ] W) ((TensorProduct.assoc ℂ U V W) z) φ) ψ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | tmul xy w =>
    induction xy using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul,map_add,LinearMap.add_apply,hx,hy]
    | tmul x y =>
      rw [contract_tmul,product_tmul,TensorProduct.assoc_tmul,
        tensorDualHomLinearEquiv_tmul,map_smul,LinearMap.smul_apply,tensorDualHomLinearEquiv_tmul,
        mul_smul]

theorem contract_ext {x y : L}
    (h : ∀ (φ : Module.Dual ℂ U) (ψ : Module.Dual ℂ V),
      contract (product φ ψ) x = contract (product φ ψ) y) : x = y := by
  apply (TensorProduct.assoc ℂ U V W).injective
  apply (tensorDualHomLinearEquiv U (V ⊗[ℂ] W)).injective
  apply LinearMap.ext
  intro φ
  apply (tensorDualHomLinearEquiv V W).injective
  apply LinearMap.ext
  intro ψ
  simpa only [contract_product] using h φ ψ

/-- Reconstruction from the two dual variables. -/
def dualTensor (f : Module.Dual ℂ U →ₗ[ℂ] Module.Dual ℂ V →ₗ[ℂ] W) : L :=
  (TensorProduct.assoc ℂ U V W).symm
    ((tensorDualHomLinearEquiv U (V ⊗[ℂ] W)).symm
      ((tensorDualHomLinearEquiv V W).symm.toLinearMap.comp f))

@[simp] theorem contract_dualTensor
    (f : Module.Dual ℂ U →ₗ[ℂ] Module.Dual ℂ V →ₗ[ℂ] W)
    (φ : Module.Dual ℂ U) (ψ : Module.Dual ℂ V) :
    contract (product φ ψ) (dualTensor f) = f φ ψ := by
  rw [contract_product,dualTensor,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

end BilinearCoefficient

end ClassicalFPP
