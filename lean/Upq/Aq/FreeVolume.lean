import Upq.Aq.ExteriorPullback
import Upq.VolumeTensor

/-! # The induced polynomial in the original tensor order -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}

namespace Order
variable {i j : Fin (d+1)} {x : (L.power (d+1)).V}

variable {w y : (L.defining.source d).V}

theorem rotate_product (A : Order n) (L : Space n) (a : ℤ) (x : (L.source (d+1)).V) :
    L.rotateExtra d (A.others L.minus a d x) =
      A.fused L.defining.minus a (-1) d (L.rotateExtra d x) := by
  have he (i j : Fin n) (v : L.Bundle) : L.defining.minus.E i j (LinearMap.id (R := ℂ) v) =
      (LinearMap.id (R := ℂ)) (L.minus.defining.E i j v) := (Aq.define_twist L (-1) i j v).symm
  exact A.peel_others L.minus L.defining.minus LinearMap.id he a x

theorem rotate_metric (A : Order n) (hl : L.Rational) (a : ℤ) (x : (L.source (d+1)).V) :
    L.rotateExtra d (A.extraMetric L.minus a d x) = Shift.form A L.defining a d (L.rotateExtra d x) := by
  rw [Shift.form_apply,← rotate_product,extraMetric,Module.End.mul_apply]
  exact (opposition_map ((hl.twist (-1)).power _) ((hl.defining.twist (-1)).power _)
    _ (L.rotate_equiv d) _ _).symm

def advance (A : Order n) (L : Space n) (a : ℤ) (d : ℕ) (t : ℝ) :
    Module.End ℂ (L.defining.source d).V :=
  L.rotateExtra d ∘ₗ A.extraAction L.minus a d t ∘ₗ L.restoreExtra d

theorem advance_apply (A : Order n) (L : Space n) (a : ℤ) (d : ℕ) (t : ℝ)
    (w : (L.defining.source d).V) :
    A.advance L a d t w =
    L.rotateExtra d (A.extraAction L.minus a d t (L.restoreExtra d w)) := rfl

theorem Generated.rotate (hl : L.Rational) {x : (L.source (d+1)).V}
    (hx : A.Generated (L.source (d+1)) x) :
    A.Generated (L.defining.source d) (L.rotateExtra d x) :=
  .natural ((hl.twist (-1)).power _) ((hl.defining.twist (-1)).power _) _ (L.rotate_equiv d) hx

theorem Generated.restore (hl : L.Rational) (hw : A.Generated (L.defining.source d) w) :
    A.Generated (L.source (d+1)) (L.restoreExtra d w) :=
  .natural ((hl.defining.twist (-1)).power _) ((hl.twist (-1)).power _) _ (L.restore_equiv d) hw

theorem Generated.rMatrix (hl : L.Rational) (hx : A.Generated (L.power (d+1)) x) (t : ℝ) :
    A.Generated (L.power (d+1)) (Order.rMatrix L d t x) := by
  rw [rMatrix_apply,L.swaps_apply]
  exact .add (.smul _ hx) ((A.generated _).sum_mem fun _ _ ↦ hx.shuffle hl _)

theorem Generated.advance (hl : L.Rational) (hw : A.Generated (L.defining.source d) w)
    (a : ℤ) (t : ℝ) : A.Generated (L.defining.source d) (A.advance L a d t w) := by
  rw [advance_apply,extraAction,Module.End.mul_apply]
  have hr := hl.twist (-1)
  exact Generated.rotate hl (.auxiliary (hr.power d) _ ((hw.restore hl).rMatrix hr _))

theorem restore_alt (hw : L.defining.minus.Signed (d := d) (-1) w) :
    L.minus.TailAlt d (L.restoreExtra d w) :=
  rotate_signed.mp (by rwa [L.rotate_restore])

variable (ha : A.Presents D) (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
    (hl : L.Rational) (hw : A.Generated (L.defining.source d) w)
    (hs : L.defining.minus.Signed (d := d) (-1) w)
include ha hp ht hl hw hs

theorem advance_alt (t : ℝ) : L.defining.minus.Signed (d := d) (-1) (A.advance L a d t w) :=
  rotate_signed.mpr (extra_action_mem ha hp ht (hl.twist (-1)) (hw.restore hl).weight
    (restore_alt hs) t).2

theorem advance_nonnegative :
    0 ≤ (⟪Shift.form A L.defining a d (A.advance L a d 1 w),w⟫_ℂ).re := by
  have he := extra_positive ha hp ht (hl.twist (-1)) (hw.restore hl).weight (restore_alt hs)
  rw [← L.rotate_inner d,rotate_metric _ hl,L.rotate_restore] at he
  exact he

theorem advance_hermitian (hy : A.Generated (L.defining.source d) y)
    (hq : L.defining.minus.Signed (d := d) (-1) y) (t : ℝ) :
    ⟪Shift.form A L.defining a d (A.advance L a d t w),y⟫_ℂ =
    ⟪Shift.form A L.defining a d w,A.advance L a d t y⟫_ℂ := by
  have he := extra_adjoint ha hp ht (hl.twist (-1)) (hw.restore hl).weight (restore_alt hs)
    (hy.restore hl).weight (restore_alt hq) t
  rw [← L.rotate_inner d,← L.rotate_inner d (L.restoreExtra d w),rotate_metric _ hl,
    rotate_metric _ hl,L.rotate_restore,L.rotate_restore] at he
  have hz : ⟪Shift.form A L.defining a d w,A.advance L a d t y⟫_ℂ =
      ⟪w,Shift.form A L.defining a d (A.advance L a d t y)⟫_ℂ :=
    fused_hermitian (d := d) ha (hl.defining.twist (-1)) hp ht (.inr rfl)
      hw.weight (hy.advance hl a t).weight hs (advance_alt ha hp ht hl hy hq t)
  rw [hz]
  exact he

end Order

section
/-! ## The action of the upper triangle on the complementary volume -/

variable {I J : Indices d n} {x : (L.power d).V}

namespace Space

theorem theta_off (hi : Function.Injective I) {p q : Fin n} (hne : p ≠ q)
    (hp : p ∈ Set.range I ∨ q ∉ Set.range I) (w : L.V) :
    (L.power d).E p q (L.theta I w) = L.theta I (L.E p q w) := by
  apply L.entries_ext
  intro J
  by_cases hj : Function.Injective J
  · rw [entry_unit,sum_eq_zero,add_zero,theta_entry,theta_entry,map_smul]
    intro k _
    split
    · rename_i e
      rw [theta_entry,orientation_vanish,zero_smul]
      rintro σ hσ
      rcases hp with ⟨j,hj'⟩|hq
      · have hu := congrFun hσ (σ.symm j)
        rw [Function.comp_apply,Equiv.apply_symm_apply,hj'] at hu
        by_cases he : σ.symm j = k
        · rw [he,Function.update_self] at hu
          exact hne hu.symm
        · rw [Function.update_of_ne he] at hu
          exact he (hj (hu.trans e))
      · exact hq ⟨σ k, (congrFun hσ k).symm.trans (Function.update_self _ _ _)⟩
    · rfl
  rw [((theta_signed hi w).units p q).repeated hj,(theta_signed hi _).repeated hj]

end Space
end

/-! ## The extra tensor factor and the alternating line -/

namespace Space
variable {I : Indices d n} {w : L.Bundle} {x : (L.power (d+1)).V}

def wedge (L : Space n) (I : Indices d n) : L.Bundle →ₗ[ℂ] (L.source (d+1)).V :=
  L.tensorMap (L.source d) (L.minus.theta I)

theorem wedge_component (I : Indices d n) (p : Fin n) (w : L.Bundle) :
    (L.source d).component p (L.wedge I w) = L.minus.theta I (L.component p w) :=
  tensor_component _ _ _

theorem wedge_column (I J : Indices d n) (w : L.Bundle) :
    L.minus.column J (L.wedge I w) = orientation I J • w := by
  apply L.bundle_ext
  intro i
  rw [map_smul]
  exact (L.minus.column_apply _ _ _).trans (by rw [entry_cons,wedge_component,theta_entry])

theorem tail_of_wedge (hi : Function.Injective I) (w : L.Bundle) :
    L.minus.TailAlt d (L.wedge I w) := by
  rw [TailAlt.components]
  intro i
  rw [wedge_component]
  exact theta_signed hi _

theorem wedge_casimir (I : Indices d n) (w : L.Bundle) :
    Order.omegaF (L.source d) (L.wedge I w) = L.wedge I (Order.omegaF L w) -
      L.wedge I w + L.minus.swaps d (L.wedge I w) := by
  apply L.minus.entries_ext (d := d+1)
  intro J
  rw [← Fin.cons_self_tail J,← L.minus.column_apply,← L.minus.column_apply]
  refine congrArg (L.minus.component (J 0)) ?_
  rw [L.minus.column_omega,swaps_apply,map_add,map_sub,map_sum,wedge_column,wedge_column,map_smul,
    ← smul_sub]
  congr 2
  apply L.bundle_ext
  intro p
  rw [map_sub]
  change L.minus.component p (Order.omegaF L.minus w) = L.component p (Order.omegaF L w) - L.component p w
  rw [Order.casimir_apply,Order.casimir_apply]
  have he (i : Fin n) : L.minus.E i p (L.minus.component i w) =
      L.E i p (L.component i w) + (if i = p then - L.component i w else 0) := by
    change (L.twist (-1)).E i p (L.component i w) = _
    rw [twist_apply]
    split <;> simp
  rw [sum_congr rfl (fun i _ ↦ he i),sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sub_eq_add_neg]

theorem TailAlt.quadratic (hx : L.TailAlt d x) :
    (x - L.swaps d x) - L.swaps d (x - L.swaps d x) = (d+1:ℂ) • (x - L.swaps d x) := by
  have he : L.swaps d (x - L.swaps d x) = ∑ _i : Fin d, -(x - L.swaps d x) := by
    rw [swaps_apply]
    exact sum_congr rfl fun i _ ↦ hx.first i
  rw [he,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_neg,
    sub_neg_eq_add,add_smul,one_smul]
  exact add_comm _ _

theorem wedge_full (hi : Function.Injective I)
    (hw : ∀ p, p ∉ Set.range I → L.component p w = 0) :
    L.wedge I w - L.minus.swaps d (L.wedge I w) = 0 := by
  let x := L.wedge I w
  have hs : L.minus.Supported (m := d+1) I x := by
    intro J h k
    rw [L.minus.entry_next,show x = L.wedge I w from rfl,wedge_component,theta_entry] at h
    induction k using Fin.cases with
    | zero => by_contra he; exact h (by rw [hw _ he,smul_zero])
    | succ k =>
      by_contra he
      exact h (by rw [orientation_out (k := k) he,zero_smul])
  have ht : L.minus.Supported (m := d+1) I (x - L.minus.swaps d x) := by
    intro J h k
    by_contra he
    have hz (σ : Perm (Fin (d+1))) : L.minus.entry J (L.minus.shuffle σ x) = 0 := by
      rw [entry_shuffle]
      by_contra h'
      exact he (by simpa only [Function.comp_apply,apply_symm_apply] using hs _ h' (σ.symm k))
    apply h
    rw [map_sub,swaps_apply,map_sum,show L.minus.entry J x = 0 by simpa only [L.minus.shuffle_one] using hz 1]
    simp only [hz,sum_const_zero,sub_zero]
  by_contra h
  exact (Nat.not_succ_le_self _) (ht.card (tail_of_wedge hi w).alternate h)

end Space

end Upq.Angular

end
