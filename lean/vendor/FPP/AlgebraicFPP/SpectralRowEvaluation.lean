import AlgebraicFPP.SpectralRowCoordinates
import AlgebraicFPP.SpectralBlockStability
import AlgebraicFPP.BalancedCoupled

/-! The angular vector and the normalized Borel evaluation on the two definite rows. -/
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

/-- The scalar compact action on the source row. The content and half
the number of other axes have been subtracted from the diagonal. -/
def Scalar (E : Mat) (a : ℝ) (v : Y) : Prop :=
  ∀ i j, E (S i) (S j) v = if i = j then (1-a-n) • v else 0

/-- Evaluation on the two triangular combinations of matrix units.
The first family includes an unpaired source axis, the second an
unpaired target axis. -/
structure Triangular (E : Mat) (x : ℕ → ℝ) (t : Y →ₗ[ℝ] ℝ) : Prop where
  upper : ∀ (i : Fin m) (j : Fin n), ∀ h : i.val ≤ j.val, ∀ w,
    t (E (T i) (S j) w) + t (E (S ⟨i.val,h.trans_lt j.isLt⟩) (S j) w) =
      if i.val = j.val then (x j - j.val) * t w else 0
  lower : ∀ (i : Fin m) (j : Fin n), ∀ h : j.val < i.val, ∀ w,
    t (E (T i) (S j) w) = t (E (T i) (T ⟨j.val,h.trans i.isLt⟩) w)

structure Angular (E : Mat) (x : ℕ → ℝ) (a : ℝ) (t : Y →ₗ[ℝ] ℝ) (v : Y) : Prop where
  size₁ : n ≤ m+1
  size₂ : m ≤ n+1
  extra : x (min n m) = 0
  more : m < n → a = 0
  less : n < m → a = 1
  normalize : t v = 1
  first : L.Scalar E a v
  second : L.swap.Scalar E (1-a) v
  forward : L.Triangular E x t
  reverse : L.swap.Triangular E x t

/-- Only covariance under the compact matrix units is required. -/
def Compact (E P : Mat) : Prop :=
  (∀ i j, AtUnit E P (S i) (S j)) ∧ (∀ i j, AtUnit E P (T i) (T j))

variable {L} {E P Q : Matrix I I (Module.End ℝ Y)} {t : Y →ₗ[ℝ] ℝ} {x : ℕ → ℝ} {v : Y} {a : ℝ}

theorem Angular.swap (h : L.Angular E x a t v) : L.swap.Angular E x (1-a) t v where
  size₁ := h.size₂
  size₂ := h.size₁
  extra := by rw [min_comm]; exact h.extra
  more he := by rw [h.less he,sub_self]
  less he := by rw [h.more he,sub_zero]
  normalize := h.normalize
  first := h.second
  second := by rw [sub_sub_cancel]; exact h.first
  forward := h.reverse
  reverse := ⟨h.forward.upper,h.forward.lower⟩

theorem compact_of (he : Covariant E P) (L : Rows I n m) : L.Compact E P :=
  ⟨fun i j ↦ he _ _,fun i j ↦ he _ _⟩

theorem Compact.mul (h : L.Compact E P) (h' : L.Compact E Q) : L.Compact E (P*Q) :=
  ⟨fun i j ↦ (h.1 i j).mul (h'.1 i j),fun i j ↦ (h.2 i j).mul (h'.2 i j)⟩

theorem Compact.project (h : L.Compact E P) : L.Compact E (MatrixUnit.project L.targets P) :=
  ⟨fun i j ↦ (h.1 i j).project (by simp),fun i j ↦ (h.2 i j).project (by simp)⟩

end Rows

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
