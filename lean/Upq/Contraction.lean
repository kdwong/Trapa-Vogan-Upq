import Upq.UpperEvaluation

/-! # Factorization of the quadratic operator at the identity -/

noncomputable section
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V} {a : Axes p n}
    {γ : Angular.Weight n} {ν : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    {ev : V →ₗ[ℂ] ℂ} {v : V}

/-- The shift in the auxiliary polynomial. -/
def offset (p n : ℕ) : ℝ := ((p : ℝ) - n + 1) / 2

/-- The matrix entries of (31) in the variable s = c − z. -/
def quad (E : Compact.Action p n V) (s : ℝ) (i j : Fin n) : Module.End ℂ V :=
  (if i = j then ((s : ℂ) * (s - p)) • (1 : Module.End ℂ V) else 0) +
    (s : ℂ) • Axes.D E i j - CB E i j

namespace Axes.Differential
variable (f : a.Differential E γ ν σ ev) (h : TensorPair.MatrixUnits E) (hv : FixedUpper E v)
include f h hv

theorem eval_CB (i j : Fin n) : ev (CB E i j v) =
    -(∑ k, ev (a.X E i k (a.Y E k j v))) + (p : ℂ) * ev (a.Y E i j v) := by
  have hp : n + (p-n) = p := by simpa using Fintype.card_congr a
  have he : (n : ℂ) + ((p-n : ℕ) : ℂ) = p := by exact_mod_cast hp
  rw [CB,LinearMap.sum_apply,map_sum,← Equiv.sum_comp a,Fintype.sum_sum_type]
  change (∑ k, ev (a.C E i k (a.B E k j v))) +
    (∑ k, ev (E (.inr i) (.inl (a.extra k)) (E (.inl (a.extra k)) (.inr j) v))) = _
  simp only [f.eval_paired h hv,f.eval_extra h hv,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [add_assoc,← add_mul,he]

theorem eval_quad (i j : Fin n) (s : ℝ) : ev (quad E s i j v) =
    (if i = j then (s : ℂ) * (s - p) * ev v else 0) +
    (s : ℂ) * ev (a.X E i j v) + ((s : ℂ) - p) * ev (a.Y E i j v) +
    ∑ k, ev (a.X E i k (a.Y E k j v)) := by
  rw [quad,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    map_sub,map_add,map_smul,smul_eq_mul,f.eval_CB h hv,a.split_D,
    LinearMap.sub_apply,LinearMap.add_apply,H,hv,sub_zero,map_add]
  split <;> simp only [LinearMap.smul_apply,Module.End.one_apply,LinearMap.zero_apply,
    map_zero,map_smul,smul_eq_mul] <;> ring

end Axes.Differential
end Upq
