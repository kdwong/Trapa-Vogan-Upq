import Upq.PairedGenerated

/-! # The Hermitian mixed form of Section 14 -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable {w y : L.paired.V} {a : ℤ}
variable (ha : A.Presents D) (hl : L.Rational)

def pairedAction (A : Order n) (L : Space n) (z t : ℝ) : Module.End ℂ L.paired.V :=
  coupling L (n+t+z-1) ∘ₗ A.P L.contragredient z

def mixedAction (A : Order n) (L : Space n) (z t : ℝ) : Module.End ℂ L.paired.V :=
  A.QQ L t ∘ₗ A.pairedAction L z t

def mixedSign (A : Order n) (L : Space n) (z t : ℝ) : Prop :=
  ∀ w ∈ L.paired.weight A.γ, 0 ≤ (⟪A.H L.paired (A.mixedAction L z t w),w⟫_ℂ).re

include hl
theorem paired_weight (hw : w ∈ L.paired.weight A.γ) (z t : ℝ) :
    A.pairedAction L z t w ∈ L.paired.weight A.γ :=
  coupling_weight (A.P_weight hl.contragredient z hw) _

theorem mixed_weight (hw : w ∈ L.paired.weight A.γ) (z t : ℝ) :
    A.mixedAction L z t w ∈ L.paired.weight A.γ :=
  QQ_weight hl (paired_weight hl hw z t) t

include ha
theorem mixed_left (hw : w ∈ L.paired.weight A.γ) (z t : ℝ) :
    A.mixedAction L z t w =
    A.P L.contragredient z (coupling L (n+t+z-1) (A.QQ L t w)) :=
  (A.mixed_exchange hl hw ha z t).symm

theorem mixed_hermitian (hw : w ∈ L.paired.weight A.γ) (hy : y ∈ L.paired.weight A.γ)
    (z t : ℝ) :
    ⟪A.H L.paired (A.mixedAction L z t w),y⟫_ℂ =
    ⟪w,A.H L.paired (A.mixedAction L z t y)⟫_ℂ := by
  have he := coupling_weight (QQ_weight hl hy t) (n+t+z-1)
  rw [mixed_left ha hl hy,mixedAction,comp_apply,QQ_hermitian hl
    (paired_weight hl hw z t) ha hy,pairedAction,comp_apply,coupling_inner,
    ← coupling_H hl A,← hermitian ha hl.contragredient.defining
      (A.P_weight hl.contragredient z hw) he,
    polynomial_hermitian ha hl.contragredient hw he]

end Order
end Upq.Angular
