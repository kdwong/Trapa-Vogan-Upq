import Upq.CompactContraction

/-! # Commutation of the quadratic coefficients on upper invariants -/

noncomputable section
open Finset
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}
namespace Contractions

abbrev left (E : Compact.Action p n V) (i : Fin n) (a : Fin p) := E (.inr i) (.inl a)
abbrev right (E : Compact.Action p n V) (a : Fin p) (i : Fin n) := E (.inl a) (.inr i)
abbrev term (E : Compact.Action p n V) (i j : Fin n) (a : Fin p) :=
  left E i a * right E a j

theorem products {A B C D : Module.End ℂ V} (h : commutator A C = 0)
    (k : commutator B D = 0) :
    commutator (A * B) (C * D) =
      A * commutator B C * D + C * commutator A D * B := by
  have h₁ : A * C = C * A := sub_eq_zero.mp h
  have h₂ : B * D = D * B := sub_eq_zero.mp k
  change A * B * (C * D) - C * D * (A * B) =
    A * (B * C - C * B) * D + C * (A * D - D * A) * B
  simp only [mul_sub,sub_mul,mul_assoc]
  rw [← mul_assoc A C,h₁,mul_assoc,h₂]
  abel

variable (h : TensorPair.MatrixUnits E)
include h

theorem correct (i j k l : Fin n) (a : Fin p) (v : V) :
    left E k a (Axes.D E i l (right E a j v)) - left E i a (Axes.D E k j (right E a l v)) =
      term E k j a (Axes.D E i l v) - Axes.D E k j (term E i l a v) := by
  have h₁ := h (.inr k) (.inr j) (.inr i) (.inl a) (right E a l v)
  have h₂ := h (.inr i) (.inr l) (.inl a) (.inr j) v
  simp only [left,Axes.D,right,term,Module.End.mul_apply,Sum.inr.injEq,reduceCtorEq,if_false,
    sub_zero,zero_sub,eq_comm (a := j) (b := i)] at h₁ h₂ ⊢
  rw [sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂,map_add]
  split <;> simp
  abel

end Contractions
end Upq
