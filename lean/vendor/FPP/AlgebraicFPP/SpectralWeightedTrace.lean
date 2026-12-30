import AlgebraicFPP.SpectralReturnTrace

/-! The trace with nonnegative compact projection coefficients. -/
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
variable {κ : Type} [Fintype κ] [LinearOrder κ]
namespace Decomposition
variable (D : Decomposition I κ)
variable (E : Matrix I I (Module.End ℝ Y)) (v : Y) (t : Y →ₗ[ℝ] ℝ)

/-- The weight is indexed first by the block lowered, second by the
block raised. Constant values within a pair of rows are implicit. -/
def weighted (h : κ → κ → ℝ) (p : ℝ[X]) : ℝ :=
  ∑ i, ∑ j, h i j * t (contraction E (D.rowSet i false) (D.rowSet j true) p p v)

variable {D E v t} {u : Y →ₗ[ℝ] ℝ} {a b : κ}

theorem InitialData.below (h : D.InitialData E v t u) {i j : κ} (hji : j < i)
    (p q : ℝ[X]) :
    contraction E (D.rowSet i false) (D.rowSet j true) p q v = 0 := by
  simp only [contraction,LinearMap.sum_apply,Module.End.mul_apply]
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ ?_
  have he : D.grade y < D.grade x := by
    rw [(D.mem_row.mp hy).1,(D.mem_row.mp hx).1]
    exact hji
  rw [h.lower q _ _ he,map_zero]

theorem InitialData.positive_weighted (h : D.InitialData E v t u) {s : ℝ} (hab : a ≤ b)
    (ha : (D.localBlock E v t a).Boundary s)
    (hb : ∀ k, a < k → k ≤ b → (D.localBlock E v t k).Above s)
    (w : κ → κ → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w i j ≠ 0 → a ≤ i ∧ j ≤ b) (hp : 0 < w a a) :
    ∃ p, 0 < D.weighted E v t w p := by
  obtain ⟨p,h₁,h₂⟩ := h.interval hab ha hb
  let f := fun i j ↦ w i j * t (contraction E (D.rowSet i false) (D.rowSet j true) p p v)
  have hn (i j) : 0 ≤ f i j := by
    by_cases he : w i j = 0
    · simp [f,he]
    obtain ⟨hi,hj⟩ := hs i j he
    rcases le_or_gt i j with hij|hji
    · exact mul_nonneg (hw i j) (h₂ i j hi hij hj)
    simp [f,h.below hji]
  refine ⟨p,?_⟩
  apply sum_pos' (fun i _ ↦ sum_nonneg fun j _ ↦ hn i j)
  exact ⟨a,mem_univ _,sum_pos' (fun j _ ↦ hn a j) ⟨a,mem_univ _,mul_pos hp h₁⟩⟩

end Decomposition

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
