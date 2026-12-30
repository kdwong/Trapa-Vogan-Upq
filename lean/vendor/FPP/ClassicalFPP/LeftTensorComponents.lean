import SharedGK.Modules.Basic
import ClassicalFPP.CompactHeckeComodule

/-! Contractions of a tensor by a linear form on its first factor. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

variable {V S T : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]

/-- Contraction on the first tensor factor. -/
def originalLeftComponent (f : V →ₗ[ℂ] ℂ) : V ⊗[ℂ] S →ₗ[ℂ] S :=
  (LinearMap.tensorComponent f).comp (TensorProduct.comm ℂ V S).toLinearMap

theorem originalLeftComponent_tmul (f : V →ₗ[ℂ] ℂ) (v : V) (s : S) :
    originalLeftComponent f (v ⊗ₜ[ℂ] s) = f v • s := by
  simp [originalLeftComponent, LinearMap.tensorComponent_tmul]

theorem originalLeftComponent_eq_lid (f : V →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] S) :
    originalLeftComponent f t = TensorProduct.lid ℂ S (f.rTensor S t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v s =>
    simp only [originalLeftComponent_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul]

theorem originalLeftComponent_contraction (f : V →ₗ[ℂ] ℂ)
    (p : S →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] S) :
    p (originalLeftComponent f t) = f (LinearMap.tensorComponent p t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v s =>
    simp only [originalLeftComponent_tmul, map_smul, LinearMap.tensorComponent_tmul,
      smul_eq_mul, mul_comm]

theorem originalLeftComponent_map (f : V →ₗ[ℂ] ℂ) (p : S →ₗ[ℂ] T)
    (t : V ⊗[ℂ] S) :
    originalLeftComponent f (TensorProduct.map LinearMap.id p t) =
      p (originalLeftComponent f t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v s =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply,
      originalLeftComponent_tmul, map_smul]

end ClassicalFPP.SectionFour
