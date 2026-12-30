import Upq.ExchangeImage

/-! # The subspace on which all columns belong to the image -/

noncomputable section
open Finset
namespace Upq.Aux
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V}
variable {t : ℝ}

/-- The subspace of W consisting of the v for which A ⊗ v is in the
image of the auxiliary polynomial at t. -/
def covered (E : Compact.Action p n V) (t : ℝ) : Submodule ℂ V where
  carrier := {v | FixedUpper E v ∧ ∀ i, atIndex i v ∈ image E t}
  zero_mem' := ⟨fun _ _ ↦ map_zero _,fun i ↦ by
    rw [show atIndex i (0 : V) = 0 by ext; simp [atIndex]]
    exact Submodule.zero_mem _⟩
  add_mem' {x y} hx hy := by
    refine ⟨fun i j ↦ by rw [map_add,hx.1 i j,hy.1 i j,add_zero],fun i ↦ ?_⟩
    rw [show atIndex i (x+y) = atIndex i x + atIndex i y by
      funext j; simp only [atIndex,Pi.add_apply]; split <;> simp]
    exact Submodule.add_mem _ (hx.2 i) (hy.2 i)
  smul_mem' c x hx := by
    refine ⟨fun i j ↦ by rw [map_smul,hx.1 i j,smul_zero],fun i ↦ ?_⟩
    rw [show atIndex i (c • x) = c • atIndex i x by
      funext j; simp only [atIndex,Pi.smul_apply]; split <;> simp]
    exact Submodule.smul_mem _ c (hx.2 i)

variable (h : TensorPair.MatrixUnits E) {y : ℝ} (hy : t < y)
include h hy

theorem trace_column (j : Fin n) {v : V} (hv : v ∈ covered E t) :
    (fun k ↦ P E y k j v) ∈ image E t := by
  have hh := Submodule.sum_mem (image E t) (t := Finset.univ)
    (fun i _ ↦ on_column h (hv.2 i) y i j)
  simp only [if_true,sum_add_distrib,← smul_sum,sum_at,sum_const,card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,← add_smul] at hh
  have hn : (y : ℂ) - t + n ≠ 0 := by
    have hr : 0 < y - t + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hr.ne'
  exact ((image E t).smul_mem_iff hn).mp hh

theorem covered_entry (i j : Fin n) {v : V} (hv : v ∈ covered E t) :
    P E y i j v ∈ covered E t := by
  refine ⟨fixed_entry h y i j hv.1,fun l ↦ ?_⟩
  have hd : (y : ℂ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy.ne')
  apply ((image E t).smul_mem_iff hd).mp
  have hm : (if l = i then (fun k ↦ P E y k j v) else 0) ∈ image E t := by
    split
    · exact trace_column h hy j hv
    · exact Submodule.zero_mem _
  simpa using (image E t).sub_mem (on_column h (hv.2 l) y i j) hm

end Upq.Aux
