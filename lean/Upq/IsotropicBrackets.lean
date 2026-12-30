import Upq.UnitBrackets

/-! # The commuting isotropic blocks and the nilradical -/

noncomputable section
namespace Upq.Axes
variable {p n : ℕ} (a : Axes p n) {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V} (h : TensorPair.MatrixUnits E)
include h

theorem X_Y (i j k l : Fin n) : commutator (a.X E i j) (a.Y E k l) = 0 := by
  simp only [X,Y,H,B,C,D,upper,map_smul,map_add,map_sub,
    LinearMap.smul_apply,LinearMap.add_apply,unit_bracket h,
    Sum.inl.injEq,Sum.inr.injEq,Equiv.apply_eq_iff_eq,reduceCtorEq,if_false]
  split_ifs <;> module

theorem X_N (i j k l : Fin n) : commutator (a.X E i j) (a.N E k l) =
    if j = k then a.N E i l else 0 := by
  simp only [X,N,H,B,C,D,upper,map_smul,map_add,map_sub,
    LinearMap.smul_apply,LinearMap.add_apply,unit_bracket h,
    Sum.inl.injEq,Sum.inr.injEq,Equiv.apply_eq_iff_eq,reduceCtorEq,if_false]
  split_ifs <;> module

theorem upper_B (i k : Fin p) (j : Fin n) :
    commutator (E (.inl i) (.inl k)) (E (.inl k) (.inr j)) = E (.inl i) (.inr j) := by
  simp [unit_bracket h]

end Upq.Axes
