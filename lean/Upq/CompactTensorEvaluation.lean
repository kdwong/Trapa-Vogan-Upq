import Upq.HarmonicFrames
import Upq.FactorEvaluation

/-! # Tensor evaluation for a simple compact factor -/

noncomputable section
open ClassicalFPP Submodule
open scoped TensorProduct
namespace Upq.Compact
variable {p q : ℕ} {V W Y : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y] {E : Action p q V}
  {F : Action p q W} {U R : Action p q Y}

namespace Split

theorem injective_lift [FiniteDimensional ℂ V] [Nontrivial V]
    (hs : ∀ S, Stable E S → S ≠ ⊥ → S = ⊤)
    (T : V →ₗ[ℂ] W →ₗ[ℂ] Y) (ht : ∀ w, Intertwines E U (T.flip w))
    (hne : ∀ w, (∀ x, T x w = 0) → w = 0) :
    Function.Injective (TensorProduct.lift T) := by
  let ι := {ij : Index p q × Index p q // sign ij.1 = sign ij.2}
  exact FactorEvaluation.injective (fun i : ι ↦ E i.val.1 i.val.2)
    (fun i ↦ U i.val.1 i.val.2) (fun S h ↦ hs S (fun i j hij ↦ h ⟨(i,j),hij⟩))
    ⊤ top_ne_bot (fun _ _ _ _ ↦ trivial) T (fun i x w ↦ ht w i x) hne

end Split
end Upq.Compact
end
