import Upq.Enveloping

/-! # Equivariance of the evaluation of an invariant tensor -/

noncomputable section
open Finset
namespace Upq.Kernel
open TensorPair Upq.Compact
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ρ : UEA p q →ₐ[ℂ] Module.End ℂ V)

theorem evaluate_action (a b : Index p q) (B : Array p q) (x : Space (Index p q) V) :
    evaluate ρ (coupled (coupled ad) a b B) x =
      coupled (units ρ) a b (evaluate ρ B x) - evaluate ρ B (coupled (units ρ) a b x) := by
  funext i j
  by_cases hi : i = b <;> by_cases hj : j = a <;>
    simp [evaluate_apply, coupled_apply, hi, hj, units, apply_ite ρ, end_ite,
      map_sum, apply_ite (ρ _), sum_add_distrib, sum_sub_distrib, sum_ite_irrel] <;> abel

theorem Invariant.intertwines {B : Array p q} (h : Invariant B) :
    Intertwines (coupled (units ρ)) (coupled (units ρ)) (evaluate ρ B) := by
  rintro ⟨⟨a,b⟩,hab⟩ x
  have H := evaluate_action ρ a b B x
  rw [h a b hab, evaluate_zero, LinearMap.zero_apply] at H
  exact (sub_eq_zero.mp H.symm).symm

theorem invariant_of_intertwines {B : Array p q}
    (h : Intertwines (coupled (units (Algebra.lmul ℂ (UEA p q))))
      (coupled (units (Algebra.lmul ℂ (UEA p q)))) (evaluate (Algebra.lmul ℂ _) B)) :
    Invariant B := by
  intro a b hab
  apply evaluate_faithful
  rw [evaluate_zero]
  apply LinearMap.ext
  intro x
  rw [evaluate_action, h ⟨(a,b),hab⟩, sub_self, LinearMap.zero_apply]

theorem Invariant.mul {B C : Array p q} (hB : Invariant B) (hC : Invariant C) :
    Invariant (product B C) := by
  apply invariant_of_intertwines
  rw [evaluate_product]
  exact (hB.intertwines _).comp (hC.intertwines _)

theorem Invariant.sub {B C : Array p q} (hB : Invariant B) (hC : Invariant C) :
    Invariant (B - C) := by
  intro a b h
  exact (LinearMap.map_sub (coupled (coupled ad) a b) B C).trans
    (by rw [hB a b h, hC a b h, sub_zero])

theorem Centralizes.intertwines {u : UEA p q} (h : Centralizes u) :
    Intertwines (units ρ) (units ρ) (ρ u) := by
  rintro ⟨⟨a,b⟩,hab⟩ x
  have H := congrArg ρ (h a b hab)
  rw [ad_apply, map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at H
  exact congrArg (fun f : Module.End ℂ V ↦ f x) H.symm

end Upq.Kernel
