import SharedGK.Modules.Basic
import AlgebraicFPP.SpectralReturnRow

/-! Intertwining the matrix action on compact columns with the real two-row matrix. -/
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

def columnMap (L : Rows I n m) (t : Y →ₗ[ℝ] ℝ) (v : Y) :
    (Mat) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) where
  toFun P := L.column P t v
  map_add' P Q := by
    apply Prod.ext
    · ext i; simp [column,d]
    · ext i
      by_cases h : i.val < m <;> simp [column,b,h]
  map_smul' r P := by
    apply Prod.ext
    · ext i; simp [column,d]
    · ext i
      by_cases h : i.val < m <;> simp [column,b,h]

theorem columnMap_one (ht : t v = 1) (L : Rows I n m) :
    L.columnMap t v 1 = (1,0) := by
  apply Prod.ext
  · ext i
    change t ((1 : Mat) (L.src i) (L.src i) v) = 1
    simp [Matrix.one_apply,ht]
  · ext i
    change L.b 1 t v i = 0
    unfold b
    split <;> simp [Matrix.one_apply]

theorem columnMap_project (L : Rows I n m) (P : Mat) :
    L.columnMap t v (MatrixUnit.project L.targets P) = target (L.columnMap t v P) := by
  rw [target_apply]
  apply Prod.ext
  · ext i
    change t (MatrixUnit.project L.targets P (L.src i) (L.src i) v) = 0
    simp [project_apply]
  · ext i
    change L.b (MatrixUnit.project L.targets P) t v i = L.b P t v i
    simp [b,project_apply]

theorem Angular.step (h : L.Angular E x a t v) (hp : L.Compact E P) :
    L.columnMap t v (E*P) =
      coupled (fun i : Fin n ↦ x i) a (L.columnMap t v P) := by
  change L.column (E*P) t v = coupled (fun i : Fin n ↦ x i) a
    (L.d P t v,L.b P t v)
  rw [coupled_apply]
  apply Prod.ext
  · ext i
    change t ((E*P) (L.src i) (L.src i) v) = (1-a) * L.d P t v i -
      total (L.d P t v) * 1 + BalancedTrace.second (fun i : Fin n ↦ x i) a (L.b P t v) i
    rw [Matrix.mul_apply,LinearMap.sum_apply,map_sum,L.sum_rows]
    simp only [Module.End.mul_apply,h.src_sum hp,h.return_sum hp,mul_one]
  ext i
  change L.b (E*P) t v i =
    BalancedTrace.first (fun i : Fin n ↦ x i) a (L.d P t v) i + a * L.b P t v i
  by_cases hi : i.val < m
  · rw [b,dif_pos hi,Matrix.mul_apply,LinearMap.sum_apply,map_sum,L.sum_rows]
    simp only [Module.End.mul_apply,h.forward_sum hp i hi,h.dst_sum hp,b,dif_pos hi]
  · rw [h.forward_last (P := P) i hi]
    simp [b,hi]

end Rows

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
