import Upq.TriangleShift
import Upq.Translation

/-! # Evaluation of each isotropic matrix unit on an equivariant column -/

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

theorem translated_entry_X (i j : Fin n) (v : W) :
    ev (a.X E i j (S j v)) =
      (if i = j then (hol (Angular.translate A.γ r) A.ν A.σ p i : ℂ) * ev (S i v) else 0) +
      (if A.earlier j i then ev (S i v) else 0) +
      (if A.earlier j i then ev (S j (L i j v)) else 0) := by
  by_cases eq : i = j
  · subst j
    simp [f.xx,Order.earlier]
  rw [if_neg eq]
  by_cases lt : A.earlier j i
  · rw [if_pos lt,if_pos lt,zero_add,add_comm]
    have hh := he i j j v
    rw [diagonal_eq,LinearMap.add_apply,if_pos rfl] at hh
    have hv := congrArg ev hh
    rw [map_add,f.yLower i j lt,add_zero,map_add] at hv
    exact hv
  · have h : A.σ.symm i < A.σ.symm j :=
      lt_of_le_of_ne (le_of_not_gt lt) (A.σ.symm.injective.ne eq)
    rw [f.xUpper i j h,if_neg lt,if_neg lt,zero_add,zero_add]

theorem translated_entry_Y (i j : Fin n) (v : W) :
    ev (a.Y E i j (S j v)) =
      (if i = j then (anti (Angular.translate A.γ r) A.ν A.σ p i : ℂ) * ev (S i v) else 0) +
      (if A.earlier i j then ev (S i v) else 0) +
      (if A.earlier i j then ev (S j (L i j v)) else 0) := by
  by_cases eq : i = j
  · subst j
    simp [f.yy,Order.earlier]
  rw [if_neg eq]
  by_cases lt : A.earlier i j
  · rw [if_pos lt,if_pos lt,zero_add,add_comm]
    have hh := he i j j v
    rw [diagonal_eq,LinearMap.add_apply,if_pos rfl] at hh
    have hv := congrArg ev hh
    rw [map_add,f.xUpper i j lt,zero_add,map_add] at hv
    exact hv
  · have h : A.σ.symm j < A.σ.symm i :=
      lt_of_le_of_ne (le_of_not_gt lt) (A.σ.symm.injective.ne (Ne.symm eq))
    rw [f.yLower i j h,if_neg lt,if_neg lt,zero_add,zero_add]

end

variable (f : a.Differential E A.γ A.ν A.σ ev) (he : Equivariant (a.diagonal E) L S)
include f he

omit f he in
private theorem translated_zero (γ : Weight n) : Angular.translate γ 0 = γ := by
  funext i
  exact add_zero _

omit he in
theorem zero_origin : a.Differential E (Angular.translate A.γ 0) A.ν A.σ ev := by
  simpa only [translated_zero] using f

theorem entry_X (i j : Fin n) (v : W) :
    ev (a.X E i j (S j v)) =
      (if i = j then (hol A.γ A.ν A.σ p i : ℂ) * ev (S i v) else 0) +
      (if A.earlier j i then ev (S i v) else 0) +
      (if A.earlier j i then ev (S j (L i j v)) else 0) := by
  simpa only [translated_zero] using f.zero_origin.translated_entry_X he i j v

theorem entry_Y (i j : Fin n) (v : W) :
    ev (a.Y E i j (S j v)) =
      (if i = j then (anti A.γ A.ν A.σ p i : ℂ) * ev (S i v) else 0) +
      (if A.earlier i j then ev (S i v) else 0) +
      (if A.earlier i j then ev (S j (L i j v)) else 0) := by
  simpa only [translated_zero] using f.zero_origin.translated_entry_Y he i j v

end Axes.Differential
end Upq
