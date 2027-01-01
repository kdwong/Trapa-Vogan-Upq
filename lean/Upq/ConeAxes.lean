import Upq.ConeDual
import Upq.NormalizedCharacter

/-! # The compact block of the final unitary factor -/

noncomputable section
open ClassicalFPP Equiv Module
namespace Upq.Angular.Cone
open Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M : Representations.{0} G.pair}
    {γ : Weight n} {ν μ : Fin n → ℝ} {σ : Perm (Fin n)} {a : Axes p n} {i : Fin n}
    {B : Metric M.V} {f g : M.V →ₗ[ℂ] ℂ} {u : ℕ → ℕ → ℂ}

def axis (a : Axes p n) (i : Fin n) : Fin (p-n+1) → Index p n :=
  Fin.cases (.inl (a.upper i)) fun k ↦ .inl (a.extra k)

theorem axis_inj (a : Axes p n) (i : Fin n) : Function.Injective (axis a i) := by
  intro k l
  cases k using Fin.cases <;> cases l using Fin.cases <;> simp [axis,Axes.upper,Axes.extra]

theorem axis_ne (a : Axes p n) (i : Fin n) (k : Fin (p-n+1)) (j : Fin n) :
    axis a i k ≠ .inr j := by cases k using Fin.cases <;> simp [axis]

theorem axis_sign (a : Axes p n) (i : Fin n) (k : Fin (p-n+1)) :
    sign (axis a i k) = sign (.inl (a.upper i) : Index p n) := by
  cases k using Fin.cases <;> rfl

variable (M : Representations.{0} G.pair) (a : Axes p n) (i : Fin n)

abbrev block (k l : Fin (p-n+1)) := G.units M (axis a i k) (axis a i l)
abbrev column (k : Fin (p-n+1)) := G.units M (axis a i k) (.inr i)
abbrev row (k : Fin (p-n+1)) := G.units M (.inr i) (axis a i k)

theorem compact_block (B : Metric M.V)
    (hb : ∀ k l : Fin p, ∀ x y, B.H (G.units M (.inl k) (.inl l) x) y =
      B.H x (G.units M (.inl l) (.inl k) y)) :
    CompactAction (block M a i) B where
  bracket j k l r x := by
    simp only [block,G.matrix_units M _ _ _ _,(axis_inj a i).eq_iff]
  adj k l x y := by
    cases k using Fin.cases <;> cases l using Fin.cases <;> exact hb _ _ x y
  finite x := by
    obtain ⟨W,h,hw,hf⟩ := (G.differential_decomposition M).1.finite x
    exact ⟨W,h,fun k l ↦ hw _ _ ((axis_sign a i k).trans (axis_sign a i l).symm),hf⟩

theorem column_bracket : Column (block M a i) (column M a i) := by
  intro j k l v
  apply sub_eq_iff_eq_add'.mp
  simp only [block,column,G.matrix_units M _ _ _ _,(axis_inj a i).eq_iff,
    if_neg (axis_ne a i _ _),sub_zero]

theorem row_bracket : Column (dual (block M a i)) (row M a i) := by
  intro j k l v
  apply sub_eq_iff_eq_add'.mp
  simp only [dual,LinearMap.neg_apply,map_neg,sub_neg_eq_add,
    neg_add_eq_sub]
  simp only [block,row,G.matrix_units M _ _ _ _,(axis_inj a i).eq_iff,
    if_neg (axis_ne a i _ _).symm,eq_comm (a := l) (b := k)]
  split <;> simp

theorem lower_commute (j k : Fin n) (l r : Fin (p-n+1)) (x : M.V) :
    Axes.D (G.units M) j k (block M a i l r x) =
    block M a i l r (Axes.D (G.units M) j k x) := by
  apply sub_eq_zero.mp
  rw [Axes.D,block,G.matrix_units M,if_neg (axis_ne a i l k).symm,
    if_neg (axis_ne a i r j).symm,sub_zero]

end Upq.Angular.Cone
end
