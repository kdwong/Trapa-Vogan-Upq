import Upq.CompactTensor

/-! # Operators on the two defining factors with coefficients in an algebra

A coefficient B i j l k acts from input (k,l) to output (i,j).
The reversed input indices put the two copies of C* ⊗ C in the same order. -/

noncomputable section
open Finset
namespace Upq
namespace Kernel
open TensorPair
variable {ι A V : Type} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [Fintype ι]

abbrev KernelSpace (ι A : Type) := Space ι (Space ι A)

def evaluate (ρ : A →ₐ[ℂ] Module.End ℂ V) (B : KernelSpace ι A) :
    Module.End ℂ (Space ι V) where
  toFun x i j := ∑ k, ∑ l, ρ (B i j l k) (x k l)
  map_add' := by intro x y; ext; simp [sum_add_distrib]
  map_smul' := by intro c x; ext; simp [smul_sum]

theorem evaluate_apply (ρ : A →ₐ[ℂ] Module.End ℂ V) (B : KernelSpace ι A)
    (x : Space ι V) (i j) : evaluate ρ B x i j = ∑ k, ∑ l, ρ (B i j l k) (x k l) := rfl

def product (B C : KernelSpace ι A) : KernelSpace ι A :=
  fun i j l k ↦ ∑ a, ∑ b, B i j b a * C a b l k

variable (ρ : A →ₐ[ℂ] Module.End ℂ V)

theorem evaluate_add (B C : KernelSpace ι A) :
    evaluate ρ (B+C) = evaluate ρ B + evaluate ρ C := by
  apply LinearMap.ext
  intro x
  funext i j
  simp [evaluate_apply, sum_add_distrib]

theorem evaluate_sub (B C : KernelSpace ι A) :
    evaluate ρ (B-C) = evaluate ρ B - evaluate ρ C := by
  apply LinearMap.ext
  intro x
  funext i j
  simp [evaluate_apply, sum_sub_distrib]

theorem evaluate_smul (c : ℂ) (B : KernelSpace ι A) :
    evaluate ρ (c • B) = c • evaluate ρ B := by
  apply LinearMap.ext
  intro x
  funext i j
  simp [evaluate_apply, smul_sum]

@[simp] theorem evaluate_zero : evaluate ρ (0 : KernelSpace ι A) = 0 := by
  apply LinearMap.ext
  intro x
  funext i j
  simp [evaluate_apply]

theorem evaluate_product (B C : KernelSpace ι A) :
    evaluate ρ (product B C) = evaluate ρ B * evaluate ρ C := by
  apply LinearMap.ext
  intro x
  funext i j
  simp only [Module.End.mul_apply, evaluate_apply, product, map_sum, map_mul,
    LinearMap.sum_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' (f := fun a b ↦
    ∑ k, ∑ l, ρ (B i j b a) (ρ (C a b l k) (x k l)))]
  simp_rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ ↦ rfl)

theorem end_ite (P : Prop) [Decidable P] (f g : Module.End ℂ V) (x : V) :
    (if P then f else g) x = if P then f x else g x := by split <;> rfl

variable [DecidableEq ι]

def scalar (u : A) : KernelSpace ι A :=
  fun i j l k ↦ if k = i then if l = j then u else 0 else 0

def first (M : ι → ι → A) : KernelSpace ι A :=
  fun i j l k ↦ if l = j then M i k else 0

def second (M : ι → ι → A) : KernelSpace ι A :=
  fun i j l k ↦ if k = i then M l j else 0

def contraction (ι : Type) [DecidableEq ι] (A : Type) [Ring A] : KernelSpace ι A :=
  fun i j l k ↦ if i = j then if l = k then 1 else 0 else 0

theorem scalar_evaluation (u : A) (x : Space ι V) (i j) :
    evaluate ρ (scalar u) x i j = ρ u (x i j) := by
  simp [evaluate_apply, scalar, apply_ite ρ, end_ite, sum_ite_irrel]

theorem first_evaluation (M : ι → ι → A) :
    evaluate ρ (first M) = left (fun i j ↦ ρ (M i j)) := by
  apply LinearMap.ext
  intro x
  funext i j
  simp [evaluate_apply, first, apply_ite ρ, end_ite]

theorem second_evaluation (M : ι → ι → A) :
    evaluate ρ (second M) = right (fun i j ↦ ρ (M i j)) := by
  apply LinearMap.ext
  intro x
  funext i j
  simp [evaluate_apply, second, apply_ite ρ, end_ite, sum_ite_irrel]

theorem contraction_evaluation :
    evaluate ρ (contraction ι A) = contract := by
  apply LinearMap.ext
  intro x
  funext i j
  by_cases h : i = j <;> simp [evaluate_apply, contraction, h, apply_ite ρ, end_ite]

omit [Fintype ι] in
def diagonal (J : ι → ℂ) (i j : ι) : A := if i = j then algebraMap ℂ A (J i) else 0

theorem first_diagonal (J : ι → ℂ) :
    evaluate ρ (first (diagonal J)) = signLeft J := by
  rw [first_evaluation]
  apply LinearMap.ext
  intro x
  funext i j
  simp [diagonal, apply_ite ρ, end_ite, Module.algebraMap_end_apply]

theorem second_diagonal (J : ι → ℂ) :
    evaluate ρ (second (diagonal J)) = signRight J := by
  rw [second_evaluation]
  apply LinearMap.ext
  intro x
  funext i j
  simp [diagonal, apply_ite ρ, end_ite, Module.algebraMap_end_apply]

theorem lmul_apply (u x : A) : Algebra.lmul ℂ A u x = u * x := rfl

theorem evaluate_faithful : Function.Injective
    (evaluate (Algebra.lmul ℂ A) (ι := ι)) := by
  intro B C h
  funext i j l k
  have he := congrArg (fun F : Module.End ℂ (Space ι A) ↦
    F (Pi.single k (Pi.single l 1)) i j) h
  simpa [evaluate_apply, lmul_apply, Pi.single_apply, ite_apply, mul_ite,
    sum_ite_irrel] using he

end Kernel
end Upq
