import Upq.PrincipalSymbol
import Upq.TensorCycles

/-! # Homogeneous polynomial functions as tensor coefficients -/

noncomputable section
open Finset
namespace Upq
namespace Kernel
variable {p q r : ℕ} {β : Type}

theorem Homogeneous.monomials {f : Mat p q → ℂ} (hf : Homogeneous r f)
    (X : β → Mat p q) (S : Submodule ℂ (β → ℂ)) (b : β → ℂ)
    (h : ∀ i j : Fin r → Index p q, (fun z ↦ b z * ∏ k, X z (i k) (j k)) ∈ S) :
    (fun z ↦ b z * f (X z)) ∈ S := by
  induction hf generalizing b with
  | constant c =>
    have hb : b ∈ S := by simpa using h Fin.elim0 Fin.elim0
    simp only [mul_comm _ c]
    exact S.smul_mem c hb
  | zero => simp only [mul_zero]; exact S.zero_mem
  | entry i j => simpa using h (fun _ ↦ i) (fun _ ↦ j)
  | add _ _ ih ik =>
    simp only [mul_add]
    exact S.add_mem (ih b h) (ik b h)
  | @mul n m f g _ _ ih ik =>
    simp only [← mul_assoc]
    apply ik
    intro i j
    simp only [mul_right_comm (b _) (f _)]
    apply ih
    intro u v
    simpa only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,mul_comm (∏ k, X _ (u k) (v k)),
      mul_assoc] using h (Fin.append u i) (Fin.append v j)

end Kernel

namespace Invariant
variable {α ι β : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem entry_product (L : β → ι → Mat α) (x y : ι → α) :
    (fun z ↦ ∏ i, L z i (x i) (y i)) ∈ LinearMap.range (coefficient L) := by
  refine ⟨Matrix.single y x 1,?_⟩
  funext z
  change Matrix.trace (Matrix.single y x 1 * box (L z)) = _
  rw [Matrix.trace_single_mul,one_smul]
  rfl

end Invariant
end Upq
