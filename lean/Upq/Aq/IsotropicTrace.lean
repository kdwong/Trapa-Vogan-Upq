import Upq.Aq.IsotropicCompact

/-! # The compact divergence and the trace of the nilradical -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

namespace Axial
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable (a : Axial p n h) (G : UnitaryPair p n)
local notation "I" => AllSlots n h

theorem reflected_sum (σ : Perm (Fin n)) (f : I → I → ℂ) :
    (∑ i, ∑ j, if level σ j < level σ i then f i j else 0) =
    ∑ i, ∑ j, if level σ j < level σ i then f (theta j) (theta i) else 0 := by
  let e : Perm I := ⟨theta,theta,theta_sq,theta_sq⟩
  conv_rhs => rw [sum_comm]
  let g := fun i j : I ↦ if level σ j < level σ i then f i j else (0:ℂ)
  change ∑ i, ∑ j, g i j = _
  rw [← Equiv.sum_comp e (fun i ↦ ∑ j, g i j)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e (g (e i))]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [e,Equiv.coe_fn_mk,g,theta_level,sub_lt_sub_iff_left]

private theorem filter_sub (b : Prop) [Decidable b] (x y : ℂ) :
    (if b then x-y else 0) = (if b then x else 0) - (if b then y else 0) := by split <;> simp

theorem filter_add (b : Prop) [Decidable b] (x y : ℂ) :
    (if b then x+y else 0) = (if b then x else 0) + (if b then y else 0) := by split <;> simp

private theorem residual (σ : Perm (Fin n)) (Y : Matrix I I ℂ) :
    (∑ i, ∑ j, if level σ j < level σ i then
        (if i = theta i then Y (theta j) j else 0) -
        (if j = theta j then Y i (theta i) else 0) else 0) = 0 := by
  simp only [filter_sub,sum_sub_distrib,sub_eq_zero]
  rw [reflected_sum σ (fun i j ↦ if i = theta i then Y (theta j) j else 0)]
  simp only [theta_sq,eq_comm]

theorem trace_sum (σ : Perm (Fin n)) (Y : I → ℂ) :
    (∑ i, ∑ j, if level σ j < level σ i then Y j - Y i else 0) =
      ∑ i, 2 * (halfModulus σ i : ℂ) * Y i := by
  simp only [filter_sub,sum_sub_distrib]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [halfModulus,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_ofNat,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  rw [mul_div_cancel₀ _ (show (2:ℂ) ≠ 0 by norm_num),sub_mul,sum_mul,sum_mul]
  simp [ite_mul]

theorem compact_entry (Z : G.g) (i j : I) :
    a.entries G ⁅a.compactRoot G i j,Z⁆ i j =
      (a.entries G Z j j - a.entries G Z i i) +
      ((if i = theta i then a.entries G Z (theta j) j else 0) -
      (if j = theta j then a.entries G Z i (theta i) else 0)) := by
  rw [compactRoot,add_lie,map_add,Matrix.add_apply,entries_lie,entries_lie,
    entries_root,entries_root,Matrix.sub_apply,Matrix.sub_apply,
    single_mul_apply_same,mul_single_apply_same,one_mul,mul_one]
  congr 1
  congr 1
  · split
    · rename_i e
      conv_lhs => arg 3; rw [e]
      rw [single_mul_apply_same,one_mul]
    · next e => rw [single_mul_apply_of_ne _ _ _ _ _ e]
  split
  · rename_i e
    conv_lhs => arg 4; rw [e]
    rw [mul_single_apply_same,mul_one]
  · next e => rw [mul_single_apply_of_ne _ _ _ _ _ e]

theorem divergence (σ : Perm (Fin n)) (Z : G.g) :
    (∑ i, ∑ j, if level σ j < level σ i then a.entries G ⁅a.compactRoot G i j,Z⁆ i j else 0) =
      ∑ i, 2 * (halfModulus σ i : ℂ) * a.entries G Z i i := by
  simp only [compact_entry,filter_add,sum_add_distrib]
  rw [residual σ (a.entries G Z),add_zero]
  exact trace_sum σ (fun i ↦ a.entries G Z i i)

end Axial
end Upq.Aq.Pf.Isotropic
end
