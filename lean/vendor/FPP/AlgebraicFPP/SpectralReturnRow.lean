import SharedGK.Modules.Basic
import AlgebraicFPP.SpectralForwardRow

/-! The second transition, with the unpaired axis in either row. -/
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

def back (L : Rows I n m) (P : Mat) (t : Y →ₗ[ℝ] ℝ) (v : Y) (j : Fin m) : ℝ :=
  if h : j.val < n then t (P (L.dst j) (L.src ⟨j.val,h⟩) v) else 0

theorem Angular.return_term (h : L.Angular E x a t v) (hp : L.Compact E P)
    (i : Fin n) (j : Fin m) :
    t (E (S i) (T j) (P (T j) (S i) v)) =
      (if i.val = j.val then (x i - i.val - a + m) * L.b P t v i else 0) -
        (if i.val ≤ j.val then L.b P t v i else 0) -
          (if j.val < i.val then L.back P t v j else 0) := by
  rcases le_or_gt i.val j.val with hij|hji
  · have hi := hij.trans_lt j.isLt
    let u : Fin m := ⟨i.val,hi⟩
    have e := h.reverse.upper i j hij (P (T j) (S i) v)
    simp only [swap_src,swap_dst] at e
    rw [h.dst_compact hp] at e
    rw [if_pos hij,if_neg hij.not_gt,b,dif_pos hi]
    by_cases he : i.val = j.val
    · have hj : j = u := Fin.ext he.symm
      subst j
      simp only [u,if_pos] at e ⊢
      linarith
    have hn : (⟨i.val,hi⟩ : Fin m) ≠ j := fun e ↦ he (congrArg Fin.val e)
    rw [if_neg hn,if_neg he] at e
    rw [if_neg he]
    linarith
  have hj := hji.trans i.isLt
  have hn : i ≠ (⟨j.val,hj⟩ : Fin n) :=
    fun e ↦ hji.ne' (congrArg (fun u : Fin n ↦ u.val) e)
  have hz : E (S i) (S ⟨j.val,hj⟩) v = (0 : ℝ) • v := by rw [h.first,if_neg hn,zero_smul]
  have e := h.reverse.lower i j hji (P (T j) (S i) v)
  simp only [swap_src,swap_dst] at e
  rw [e,compact_action (hp.1 _ _) hz]
  simp [hji.ne',hji.not_ge,hji,back,hj]

theorem Angular.back_sum (h : L.Angular E x a t v) (P : Mat) (i : Fin n) :
    (∑ j : Fin m with j.val < i.val, L.back P t v j) =
      ∑ j with j < i, L.b P t v j := by
  have hn := h.size₁
  refine sum_bij (fun j hj ↦ (⟨j.val,lt_trans (mem_filter.mp hj).2 i.isLt⟩ : Fin n))
    (fun j hj ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
    (fun _ _ _ _ e ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.val) e)) ?_ ?_
  · intro j hj
    have hij := (mem_filter.mp hj).2
    exact ⟨⟨j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,hij⟩,rfl⟩
  · intro j hj
    simp only [back,b,dif_pos (lt_trans (mem_filter.mp hj).2 i.isLt),dif_pos j.isLt]

theorem Angular.return_sum (h : L.Angular E x a t v) (hp : L.Compact E P)
    (i : Fin n) :
    (∑ j, t (E (S i) (T j) (P (T j) (S i) v))) =
      BalancedTrace.second (fun k : Fin n ↦ x k.val) a (L.b P t v) i := by
  change _ = (x i * L.b P t v i - (∑ j with j < i, L.b P t v j)) - a * L.b P t v i
  simp only [h.return_term hp i,sum_sub_distrib,← sum_filter,h.back_sum P i]
  by_cases hi : i.val < m
  · let k : Fin m := ⟨i.val,hi⟩
    have he : univ.filter (fun j : Fin m ↦ i.val = j.val) = {k} := by
      ext j; simp [k,Fin.ext_iff,eq_comm]
    have hc : ((univ.filter (fun j : Fin m ↦ i.val ≤ j.val)).card : ℝ) =
        (m : ℝ) - i.val := card_after k
    rw [he,sum_singleton,sum_const,nsmul_eq_mul,hc]
    ring
  rw [show L.b P t v i = 0 by simp [b,hi]]
  simp

end Rows

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
