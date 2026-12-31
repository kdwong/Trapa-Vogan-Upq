import Upq.CyclicFactor
import ClassicalFPP.CompactHeckeComodule

/-! # The scalar commutant of an outer tensor product -/

noncomputable section
open ClassicalFPP
open scoped TensorProduct
namespace Upq.Aq
variable {ι V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Scalar endomorphisms, with the scalar recovered by a fixed matrix coefficient. -/
structure ScalarCommutant (X : ι → Module.End ℂ V) (v : V) (φ : Module.Dual ℂ V) : Prop where
  value : φ v = 1
  scalar : ∀ A : Module.End ℂ V, (∀ i w, A (X i w) = X i (A w)) →
    ∀ w, A w = φ (A v) • w

namespace ScalarCommutant
open LinearMap TensorProduct
variable {v : V} {w : W} {φ : Module.Dual ℂ V} {ψ : Module.Dual ℂ W}
  {X : ι → Module.End ℂ V} {Y : ι → Module.End ℂ W}

def product (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) : Module.Dual ℂ (V ⊗[ℂ] W) :=
  φ.comp (tensorComponent ψ)

theorem product_tmul (x : V) (y : W) : product φ ψ (x ⊗ₜ[ℂ] y) = ψ y * φ x := by
  simp [product,tensorComponent_tmul]

def first (φ : Module.Dual ℂ V) : (V ⊗[ℂ] W) →ₗ[ℂ] W :=
  (tensorComponent φ).comp (TensorProduct.comm ℂ V W).toLinearMap

theorem first_tmul (x : V) (y : W) : first φ (x ⊗ₜ[ℂ] y) = φ x • y := by
  simp [first,tensorComponent_tmul]

theorem exchange (t : V ⊗[ℂ] W) : φ (tensorComponent ψ t) = ψ (first φ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp [first_tmul,tensorComponent_tmul,mul_comm]

theorem tensor (hX : ScalarCommutant X v φ) (hY : ScalarCommutant Y w ψ)
    (hs : ∀ i, X i = 0 ∨ Y i = 0)
    (Z : ι → Module.End ℂ (V ⊗[ℂ] W))
    (ht : ∀ i x y, Z i (x ⊗ₜ[ℂ] y) = X i x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] Y i y) :
    ScalarCommutant Z (v ⊗ₜ[ℂ] w) (product φ ψ) := by
  refine ⟨by rw [product_tmul,hX.value,hY.value,one_mul],fun A hA t ↦ ?_⟩
  let B := (first φ).comp (A.comp (TensorProduct.mk ℂ V W v))
  have hb (i : ι) (y) : B (Y i y) = Y i (B y) := by
    rcases hs i with h|h
    · have hu (x y) : Z i (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] Y i y := by
        rw [ht,h,LinearMap.zero_apply,zero_tmul,zero_add]
      have hf (u) : first φ (Z i u) = Y i (first φ u) := by
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add,ha,hb]
        | tmul x y => rw [hu,first_tmul,first_tmul,map_smul]
      change first φ (A (v ⊗ₜ[ℂ] Y i y)) = Y i (first φ (A (v ⊗ₜ[ℂ] y)))
      rw [← hu,hA,hf]
    rw [h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add,hs,ht,smul_add]
  | tmul x y =>
    apply CompactHecke.tensor_eq_of_components
    intro f
    let C := (tensorComponent f).comp (A.comp ((TensorProduct.mk ℂ V W).flip y))
    have hc (i : ι) (u) : C (X i u) = X i (C u) := by
      rcases hs i with h|h
      · rw [h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
      have hu (x y) : Z i (x ⊗ₜ[ℂ] y) = X i x ⊗ₜ[ℂ] y := by
        rw [ht,h,LinearMap.zero_apply,tmul_zero,add_zero]
      have hf (z) : tensorComponent f (Z i z) = X i (tensorComponent f z) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add,ha,hb]
        | tmul x y => rw [hu,tensorComponent_tmul,tensorComponent_tmul,map_smul]
      change tensorComponent f (A (X i u ⊗ₜ[ℂ] y)) = X i (tensorComponent f (A (u ⊗ₜ[ℂ] y)))
      rw [← hu,hA,hf]
    have he (g : Module.Dual ℂ W) (z : W) : φ (tensorComponent g (A (v ⊗ₜ[ℂ] z))) =
        g (B z) := exchange _
    refine (hX.scalar C hc x).trans ?_
    change φ (tensorComponent f (A (v ⊗ₜ[ℂ] y))) • x =
      tensorComponent f (φ (tensorComponent ψ (A (v ⊗ₜ[ℂ] w))) • (x ⊗ₜ[ℂ] y))
    rw [he,he,hY.scalar B hb y,map_smul,map_smul,tensorComponent_tmul,smul_eq_mul,smul_smul]

end ScalarCommutant
end Upq.Aq
end
