import AlgebraicFPP.SpectralRowEvaluation

/-! Evaluation of the compact summands in a polynomial column. -/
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

variable (P : Matrix I I (Module.End ℝ Y)) (t : Y →ₗ[ℝ] ℝ) (v : Y)

/-- The source and target coefficients of a column. When the
source has an unpaired axis its target coefficient is zero. -/
def d (i : Fin n) : ℝ := t (P (S i) (S i) v)

def b (i : Fin n) : ℝ :=
  if h : i.val < m then t (P (T ⟨i.val,h⟩) (S i) v) else 0

def column : (Fin n → ℝ) × (Fin n → ℝ) := (L.d P t v,L.b P t v)

variable {L P t v} {E : Matrix I I (Module.End ℝ Y)} {x : ℕ → ℝ} {a : ℝ}

theorem compact_action {i j : I} {c : ℝ} (h : AtUnit E P i j)
    (e : E i j v = c • v) (k l : I) (t : Y →ₗ[ℝ] ℝ) :
    t (E i j (P k l v)) = c * t (P k l v) +
      (if j = k then t (P i l v) else 0) - (if i = l then t (P k j v) else 0) := by
  have g := DFunLike.congr_fun (h k l) v
  rw [comm_apply,e,map_smul,LinearMap.sub_apply] at g
  rw [sub_eq_iff_eq_add.mp g,map_add,map_sub,map_smul,smul_eq_mul]
  split_ifs <;> (try simp only [LinearMap.zero_apply,map_zero]) <;> ring

theorem Angular.src_compact (h : L.Angular E x a t v) (hp : L.Compact E P) (i j : Fin n) :
    t (E (S i) (S j) (P (S j) (S i) v)) =
      (if i = j then (1-a-n) * L.d P t v i else 0) + L.d P t v i - L.d P t v j := by
  have e : E (S i) (S j) v = (if i = j then 1-a-n else 0) • v := by
    rw [h.first i j]; split <;> simp
  rw [compact_action (hp.1 i j) e]
  by_cases he : i = j <;> simp [he,d]

theorem Angular.dst_compact (h : L.Angular E x a t v) (hp : L.Compact E P)
    (i j : Fin m) (k : Fin n) :
    t (E (T i) (T j) (P (T j) (S k) v)) =
      (if i = j then (a-m) * t (P (T i) (S k) v) else 0) + t (P (T i) (S k) v) := by
  have e : E (T i) (T j) v = (if i = j then a-m else 0) • v := by
    have e := h.second i j
    rw [sub_sub_cancel] at e
    rw [show E (T i) (T j) v = _ from e]
    split <;> simp
  rw [compact_action (hp.2 i j) e]
  by_cases he : i = j <;> simp [he]

theorem Angular.src_sum (h : L.Angular E x a t v) (hp : L.Compact E P) (i : Fin n) :
    (∑ j, t (E (S i) (S j) (P (S j) (S i) v))) =
      (1-a) * L.d P t v i - BalancedTrace.total (L.d P t v) := by
  simp only [h.src_compact hp,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,BalancedTrace.total,
    LinearMap.coe_mk,AddHom.coe_mk]
  ring

theorem Angular.dst_sum (h : L.Angular E x a t v) (hp : L.Compact E P)
    (i : Fin m) (k : Fin n) :
    (∑ j, t (E (T i) (T j) (P (T j) (S k) v))) = a * t (P (T i) (S k) v) := by
  simp only [h.dst_compact hp,sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Rows

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
