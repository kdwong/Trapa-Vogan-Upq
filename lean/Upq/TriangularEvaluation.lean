import Upq.StrictEntries

/-! # The two triangular matrices on the spaces of linear functionals -/

noncomputable section
open LinearMap Finset
namespace Upq
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
namespace Axes.Differential
open Column Angular
variable {p : ℕ} {E : Compact.Action p n V} {a : Axes p n}
    {ev : V →ₗ[ℂ] ℂ} {S : Column n W V} {L : Entry n W} {A : Order n}
section
variable {r : ℤ} (f : a.Differential E (Angular.translate A.γ r) A.ν A.σ ev) (he : Equivariant (a.diagonal E) L S)
include f he

theorem translated_X (i : Fin n) (v : W) (z : ℝ) :
    ev (act (a.X E) (((offset p n - (z + (r:ℝ)/2) : ℝ) : ℂ) - p) S i v) =
      (((A.row i).u : ℂ) - z) * ev (S i v) +
        ∑ j, if A.earlier j i then ev (S j (L i j v)) else 0 := by
  rw [act_apply,map_add,map_smul,smul_eq_mul,map_sum]
  simp only [f.translated_entry_X he,sum_add_distrib,sum_ite_eq,mem_univ,if_true,A.sum_earlier]
  rw [← A.hol_shift i p z]
  simp only [hol,Angular.translate,Int.cast_add]
  push_cast
  ring

theorem translated_Y (i : Fin n) (v : W) (z : ℝ) :
    ev (act (a.Y E) (((offset p n - (z + (r:ℝ)/2) : ℝ) : ℂ)) S i v) =
      (((A.row i).v : ℂ) - z) * ev (S i v) +
        ∑ j, if A.earlier i j then ev (S j (L i j v)) else 0 := by
  rw [act_apply,map_add,map_smul,smul_eq_mul,map_sum]
  simp only [f.translated_entry_Y he,sum_add_distrib,sum_ite_eq,mem_univ,if_true,A.sum_later]
  rw [← A.anti_shift i p z]
  simp only [anti,Angular.translate,Int.cast_add]
  push_cast
  ring

end

variable (f : a.Differential E A.γ A.ν A.σ ev) (he : Equivariant (a.diagonal E) L S)
include f he

theorem eval_X (i : Fin n) (v : W) (z : ℝ) :
    ev (act (a.X E) (((offset p n - z : ℝ) : ℂ) - p) S i v) =
      (((A.row i).u : ℂ) - z) * ev (S i v) +
        ∑ j, if A.earlier j i then ev (S j (L i j v)) else 0 := by
  simpa only [Int.cast_zero, zero_div, add_zero] using f.zero_origin.translated_X he i v z

theorem eval_Y (i : Fin n) (v : W) (z : ℝ) :
    ev (act (a.Y E) (((offset p n - z : ℝ) : ℂ)) S i v) =
      (((A.row i).v : ℂ) - z) * ev (S i v) +
        ∑ j, if A.earlier i j then ev (S j (L i j v)) else 0 := by
  simpa only [Int.cast_zero, zero_div, add_zero] using f.zero_origin.translated_Y he i v z

end Axes.Differential
end Upq
