import Upq.IsotropicBrackets
import Upq.NormalizedFlag

/-! # The off-diagonal contraction on upper invariants, Proposition 6.1 -/

noncomputable section
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}

def FixedUpper (E : Compact.Action p n V) (v : V) :=
  ∀ k l, E (.inl k) (.inl l) v = 0

def CB (E : Compact.Action p n V) (i j : Fin n) : Module.End ℂ V :=
  ∑ k : Fin p, E (.inr i) (.inl k) * E (.inl k) (.inr j)

namespace Axes
variable (a : Axes p n)

theorem split_B (i j : Fin n) : a.B E i j = a.H E i j - a.Y E i j - a.N E i j := by
  unfold Y N
  module

theorem split_C (i j : Fin n) : a.C E i j = a.X E i j + a.N E i j - a.H E i j := by
  unfold X N
  module

theorem split_D (i j : Fin n) : D E i j = a.X E i j + a.Y E i j - a.H E i j := by
  unfold X Y
  module

variable {a} {γ : Angular.Weight n} {ν : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
  {ev : V →ₗ[ℂ] ℂ} {v : V} (f : a.Differential E γ ν σ ev)
  (h : TensorPair.MatrixUnits E) (hv : FixedUpper E v)

theorem upper_B_apply (i k : Fin p) (j : Fin n)
    (h : TensorPair.MatrixUnits E) (hv : FixedUpper E v) :
    E (.inl i) (.inl k) (E (.inl k) (.inr j) v) = E (.inl i) (.inr j) v := by
  rw [commutator_eq (upper_B h _ _ _),hv,map_zero,zero_add]

include f hv
theorem Differential.eval_B (i j : Fin n) : ev (a.B E i j v) = -ev (a.Y E i j v) := by
  rw [a.split_B,LinearMap.sub_apply,LinearMap.sub_apply,H,hv,map_sub,map_sub,f.xy,map_zero]
  abel

include h

theorem Differential.eval_paired (i k j : Fin n) :
    ev (a.C E i k (a.B E k j v)) =
      -ev (a.X E i k (a.Y E k j v)) + ev (a.Y E i j v) := by
  have hh : a.H E i k (a.B E k j v) = a.B E i j v := upper_B_apply _ _ _ h hv
  rw [a.split_C,LinearMap.sub_apply,LinearMap.add_apply,hh,map_sub,map_add,f.xy,f.eval_B hv,
    a.split_B,LinearMap.sub_apply,LinearMap.sub_apply,H,hv,zero_sub,map_sub,map_neg,
    commutator_eq (a.X_N h _ _ _ _),if_pos rfl,map_sub,map_add,f.xy,f.xy,map_neg]
  abel

theorem Differential.eval_extra (i j : Fin n) (k : Fin (p-n)) :
    ev (E (.inr i) (.inl (a.extra k)) (E (.inl (a.extra k)) (.inr j) v)) =
      ev (a.Y E i j v) := by
  have he := f.xExtra i k (E (.inl (a.extra k)) (.inr j) v)
  rw [map_add,upper_B_apply _ _ _ h hv] at he
  change ev (a.B E i j v) + _ = 0 at he
  rw [f.eval_B hv,neg_add_eq_zero] at he
  exact he.symm

end Axes
end Upq
