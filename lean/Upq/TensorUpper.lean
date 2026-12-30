import Upq.TensorResolution

/-! # Extending a triangular system by the identity -/

noncomputable section
open LinearMap
open scoped TensorProduct
namespace Upq.Angular.Order.BlockUpper
open Interlacing
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {A B : Order n} {P : Fin n → Module.End ℂ V} {T : Fin n → Module.End ℂ W}
    {F : Module.End ℂ V} {G : Module.End ℂ W} {d e : Fin n → ℝ}

theorem transport (h : A.BlockUpper P F d)
    (ha : ∀ i j, B.earlier i j → A.earlier i j) (he : ∀ i, d i = e i) :
    B.BlockUpper P F e :=
  ⟨fun i x ↦ by rw [h.diag,he],fun {_ _} hij ↦ h.zero (ha _ _ hij)⟩

theorem tensorLeft (h : A.BlockUpper P F d) (W : Type) [AddCommGroup W] [Module ℂ W] :
    A.BlockUpper (fun i ↦ onLeft W (P i)) (onLeft W F) d := by
  constructor
  · intro i z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw,smul_add]
    | tmul x y => simp only [onLeft_apply,h.diag,TensorProduct.smul_tmul']
  · intro i j hij z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw,add_zero]
    | tmul x y => simp only [onLeft_apply,h.zero hij,TensorProduct.zero_tmul]

theorem tensorRight (h : A.BlockUpper T G d) (V : Type) [AddCommGroup V] [Module ℂ V] :
    A.BlockUpper (fun i ↦ onRight V (T i)) (onRight V G) d := by
  constructor
  · intro i z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw,smul_add]
    | tmul x y => simp only [onRight_apply,h.diag,TensorProduct.tmul_smul]
  · intro i j hij z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw,add_zero]
    | tmul x y => simp only [onRight_apply,h.zero hij,TensorProduct.tmul_zero]

end Upq.Angular.Order.BlockUpper
