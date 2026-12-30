import Upq.CompactK
import Upq.DefiningRational

/-! # Equivariance of the split Casimir and commutation with opposition -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}

theorem omegaF_equivariant (hl : L.Rational) (k l : Fin n) (x : L.Bundle) :
    L.defining.E k l (Order.omegaF L x) = Order.omegaF L (L.defining.E k l x) := by
  apply L.bundle_ext
  intro i
  rw [L.defining_apply,Order.casimir_apply,Order.casimir_apply,Order.casimir_apply,map_sum]
  have h (j : Fin n) := sub_eq_iff_eq_add.mp (hl.bracket k l j i (L.component j x))
  simp only [h,L.defining_apply,map_add,apply_ite (L.E _ _),map_zero,sum_add_distrib,sum_sub_distrib,
    sum_ite_irrel,sum_ite_eq,mem_univ,if_true,sum_const_zero]
  abel

theorem K_equivariant (hl : L.Rational) (b : ℤ) (k l : Fin n) (x : L.Bundle) :
    L.defining.E k l (L.K b x) = L.K b (L.defining.E k l x) := by
  rw [K_apply,K_apply,map_sub,map_smul,omegaF_equivariant hl]

theorem opposition_map {N : Space n} (hl : L.Rational) (hn : N.Rational)
    (f : L.V →ₗ[ℂ] N.V) (hf : ∀ i j x, N.E i j (f x) = f (L.E i j x))
    (A : Order n) (x : L.V) : A.H N (f x) = f (A.H L x) := by
  have he (i j : Fin n) (t : ℝ) (y : L.V) :
      N.exchange A.γ i j t (f y) = f (L.exchange A.γ i j t y) := by
    unfold exchange
    apply Hermitian.spectral_map
    intro v
    unfold raise
    split <;> simp only [hl.adjoint,hn.adjoint,Module.End.mul_apply,hf]
  unfold Order.H
  generalize A.word = w
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [Order.operator,Order.operator,Module.End.mul_apply,Module.End.mul_apply,he,ih]

theorem K_opposition (hl : L.Rational) (b : ℤ) (A : Order n) (x : L.Bundle) :
    A.H L.defining (L.K b x) = L.K b (A.H L.defining x) :=
  opposition_map hl.defining hl.defining (L.K b) (K_equivariant hl b) A x

end Upq.Angular.Space
