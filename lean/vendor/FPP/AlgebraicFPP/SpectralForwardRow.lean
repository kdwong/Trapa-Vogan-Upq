import SharedGK.Modules.Basic
import AlgebraicFPP.SpectralRowCompactAction

/-! The contraction into the row to be raised. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℝ Y]
local notation "EndY" => Module.End ℝ Y
local notation "Mat" => Matrix I I (Module.End ℝ Y)
variable {n m : ℕ}
namespace Rows
variable (L : Rows I n m)
local notation "S" => L.src
local notation "T" => L.dst
open BalancedTrace
variable {L} {E P : Matrix I I (Module.End ℝ Y)} {t : Y →ₗ[ℝ] ℝ} {x : ℕ → ℝ} {v : Y} {a : ℝ}

theorem Angular.forward_term (h : L.Angular E x a t v) (hp : L.Compact E P)
    (i j : Fin n) (hi : i.val < m) :
    t (E (T ⟨i.val,hi⟩) (S j) (P (S j) (S i) v)) =
      (if i = j then (x i - i.val - 1 + a + n) * L.d P t v i else 0) -
      (if i ≤ j then L.d P t v i else 0) + L.d P t v j -
      (if j < i then L.d P t v j else 0) := by
  rcases le_or_gt i j with hij|hji
  · have e := h.forward.upper ⟨i.val,hi⟩ j hij (P (S j) (S i) v)
    change _ + t (E (S i) (S j) (P (S j) (S i) v)) =
      if i.val = j.val then _ else _ at e
    rw [h.src_compact hp] at e
    by_cases he : i = j
    · subst j
      simp only [d,if_pos,le_refl,lt_self_iff_false,if_false] at e ⊢
      linarith
    simp only [if_neg he,if_pos hij,if_neg hij.not_gt,Fin.val_inj] at e ⊢
    linarith
  have hk : j.val < m := lt_trans hji hi
  have ht : (⟨j.val,hk⟩ : Fin m) ≠ ⟨i.val,hi⟩ := fun e ↦ hji.ne (Fin.ext (congrArg (fun y : Fin m ↦ y.val) e))
  have hz : E (T ⟨i.val,hi⟩) (T ⟨j.val,hk⟩) v = (0 : ℝ) • v := by
    simpa only [swap_dst,swap_src,if_neg ht.symm,zero_smul] using
      h.second ⟨i.val,hi⟩ ⟨j.val,hk⟩
  rw [h.forward.lower _ _ hji,compact_action (hp.2 _ _) hz]
  simp [hji,hji.not_ge,hji.ne']

theorem card_after {q : ℕ} (i : Fin q) :
    ((univ.filter (fun j ↦ i ≤ j)).card : ℝ) = (q : ℝ) - i.val := by
  have e : univ.filter (fun j ↦ i ≤ j) = Ici i := by ext; simp
  rw [e,Fin.card_Ici,Nat.cast_sub i.isLt.le]

theorem Angular.forward_sum (h : L.Angular E x a t v) (hp : L.Compact E P)
    (i : Fin n) (hi : i.val < m) :
    (∑ j, t (E (T ⟨i.val,hi⟩) (S j) (P (S j) (S i) v))) =
      BalancedTrace.first (fun k : Fin n ↦ x k.val) a (L.d P t v) i := by
  simp only [h.forward_term hp i _ hi,sum_sub_distrib,sum_add_distrib,sum_ite_eq,
    mem_univ,if_true,← sum_filter,sum_const,nsmul_eq_mul,card_after]
  simp only [BalancedTrace.first,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
    triangular,total,LinearMap.coe_mk,AddHom.coe_mk]
  ring

theorem Angular.forward_last {P : Matrix I I (Module.End ℝ Y)} (h : L.Angular E x a t v) (i : Fin n)
    (hi : ¬ i.val < m) :
    BalancedTrace.first (fun k : Fin n ↦ x k.val) a (L.d P t v) i = 0 := by
  have hn := h.size₁
  have he : ∀ j : Fin n, ¬j < i ↔ j = i := by intro j; omega
  have hx : x i = 0 := by rw [show i.val = min n m by omega,h.extra]
  have e := sum_filter_add_sum_filter_not univ (fun j ↦ j < i) (L.d P t v)
  simp only [he,filter_eq',mem_univ,if_true,sum_singleton] at e
  change x i * L.d P t v i - (∑ j with j < i, L.d P t v j) +
      (a-1) * L.d P t v i + (∑ j, L.d P t v j) * 1 = 0
  rw [hx,h.more (by omega),← e]
  ring

end Rows

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
