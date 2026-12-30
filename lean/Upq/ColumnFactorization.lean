import Upq.DiagonalAction

/-! # Evaluation of (31) on a column of upper-invariant vectors -/

noncomputable section
open LinearMap Finset
namespace Upq
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
namespace Axes.Differential
open Column
variable {p : ℕ} {E : Compact.Action p n V} {a : Axes p n}
    {γ : Angular.Weight n} {ν : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    {ev : V →ₗ[ℂ] ℂ} {S : Column n W V}

theorem factor (f : a.Differential E γ ν σ ev) (h : TensorPair.MatrixUnits E)
    (hf : ∀ j v, FixedUpper E (S j v)) (s : ℝ) (i : Fin n) (v : W) :
    ev (act (quad E s) 0 S i v) =
      ev (act (a.X E) (s - (p : ℂ)) (act (a.Y E) s S) i v) := by
  rw [act_apply,zero_smul,zero_add,map_sum]
  simp only [fun j ↦ f.eval_quad h (hf j v) i j s,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  rw [sum_comm (f := fun j k ↦ ev (a.X E i k (a.Y E k j (S j v))))]
  simp only [act_apply,map_add,map_smul,map_sum,smul_eq_mul,sum_add_distrib,← mul_sum]
  ring

end Axes.Differential
end Upq
