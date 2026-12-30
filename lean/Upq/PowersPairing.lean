import Upq.JointSpan

/-! # Powers of an operator symmetric for a possibly degenerate form -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def Compatible (S : Submodule ℂ V) (A P : Module.End ℂ V) :=
  ∀ x ∈ S, ∀ y ∈ S, ⟪A (P x),y⟫_ℂ = ⟪A x,P y⟫_ℂ

variable {S : Submodule ℂ V} {P A : Module.End ℂ V} {x y : V}

theorem powers_mem (h : ∀ v ∈ S, P v ∈ S) (hx : x ∈ S) (m : ℕ) : (P^m) x ∈ S := by
  induction m with
  | zero => rwa [pow_zero,Module.End.one_apply]
  | succ m ih => rw [pow_succ',Module.End.mul_apply]; exact h _ ih

theorem Compatible.powers (hc : Compatible S A P) (h : ∀ v ∈ S, P v ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (m n : ℕ) :
    ⟪A ((P^m) x),(P^n) y⟫_ℂ = ⟪A ((P^(n+m)) x),y⟫_ℂ := by
  induction n generalizing m with
  | zero => rw [pow_zero,Module.End.one_apply,zero_add]
  | succ n ih =>
    rw [pow_succ' P n,Module.End.mul_apply,← hc _ (powers_mem h hx m) _ (powers_mem h hy n),
      ← Module.End.mul_apply P (P^m),← pow_succ',ih,Nat.succ_add,Nat.add_succ]

end Upq.Hermitian
