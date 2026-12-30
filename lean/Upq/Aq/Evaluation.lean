import Upq.Aq.Grades
import Upq.Aq.Coefficients

/-! # Evaluation at the unit in the coinduced module -/

noncomputable section
open ClassicalFPP Finset
namespace Upq.Aq.Relative

/-- Evaluation on coinduction from the positive parabolic. Only the
inducing action and the vanishing on the nilradical are specified. -/
structure Evaluation {p q : ℕ} (m : ℕ) (e : ℤ) (G : UnitaryPair p q)
    (X : Representations.{0} G.pair) where
  I : Type
  [group : AddCommGroup I]
  [module : Module ℂ I]
  E : Compact.Action (p+2*m) q I
  bracket : TensorPair.MatrixUnits E
  order : (Fin m ⊕ Fin p ⊕ Fin m) ≃ Fin (p+2*m)
  ev : I →ₗ[ℂ] X.V
  left : ∀ k j v, ev (E (.inl (order (.inl k))) (.inr j) v) = 0
  right : ∀ k i v, ev (E (.inr i) (.inl (order (.inr (.inr k)))) v) = 0
  scalar : ∀ k v, ev (E (.inl (order (.inl k))) (.inl (order (.inl k))) v) =
    ((e:ℂ) + p + q + m) • ev v
  lower : ∀ i j v, ev (Axes.D E i j v) = Axes.D (G.units X) i j (ev v)
  up : ∀ k j v, ev (E (.inl (order (.inr (.inl k)))) (.inr j) v) =
    G.units X (.inl k) (.inr j) (ev v)
  down : ∀ i k v, ev (E (.inr i) (.inl (order (.inr (.inl k)))) v) =
    G.units X (.inr i) (.inl k) (ev v)

attribute [instance] Evaluation.group Evaluation.module

namespace Evaluation
variable {p q m : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  (F : Evaluation m (-(q:ℤ)) G X)

theorem left_term (i j : Fin q) (k : Fin m) (v : F.I) :
    let a := F.order (.inl k)
    F.ev (F.E (.inr i) (.inl a) (F.E (.inl a) (.inr j) v)) =
      Axes.D (G.units X) i j (F.ev v) -
        (if i = j then ((p:ℂ) + m) • F.ev v else 0) := by
  dsimp only
  rw [commutator_eq (unit_bracket F.bracket _ _ _ _),map_add,F.left,zero_add]
  simp only [Sum.inr.injEq,if_true,LinearMap.sub_apply,map_sub]
  split <;> simp [← show ∀ a b, Axes.D F.E a b = F.E (.inr a) (.inr b) from
    fun _ _ ↦ rfl,F.lower,F.scalar,neg_add_cancel_comm]

theorem contraction (i j : Fin q) (v : F.I) :
    F.ev (CB F.E i j v) = CB (G.units X) i j (F.ev v) + (m:ℂ) •
      Axes.D (G.units X) i j (F.ev v) -
        (if i = j then ((m:ℂ) * (p + m)) • F.ev v else 0) := by
  simp only [CB,LinearMap.sum_apply,Module.End.mul_apply,map_sum]
  rw [← Equiv.sum_comp F.order, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [F.left_term,F.down,F.up,F.right,sum_const_zero,add_zero,sum_const,
    card_univ,Fintype.card_fin]
  split <;> simp only [smul_sub,mul_smul,Nat.cast_smul_eq_nsmul, sub_zero] <;> abel

theorem shift (p q m : ℕ) : offset (p+2*m) q = offset p q + m := by
  unfold offset
  push_cast
  ring

theorem polynomial (z : ℝ) (i j : Fin q) (v : F.I) :
    F.ev (Aux.P F.E z i j v) = Aux.P (G.units X) z i j (F.ev v) := by
  simp only [Aux.P,quad,shift,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    map_sub,map_add,map_smul,F.lower,F.contraction]
  split <;> simp only [LinearMap.smul_apply,Module.End.one_apply,LinearMap.zero_apply,
    map_zero,map_smul] <;> push_cast <;> module

end Evaluation
end Upq.Aq.Relative
