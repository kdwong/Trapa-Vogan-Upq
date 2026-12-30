import AlgebraicFPP.SpectralExchangeCoefficient
import SharedGK.Modules.Basic
import AlgebraicFPP.SpectralTruncatedTrace
import AlgebraicFPP.SpectralIntervalTrace

/-! The trace of the return transition and its sign on a finite interval. -/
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

variable {D} {E : Matrix I I (Module.End ℝ Y)} {v : Y} {t u : Y →ₗ[ℝ] ℝ} {a b i j : κ}

theorem InitialData.exchange (h : D.InitialData E v t u) (hi : i ≤ b) (hj : j ≤ b)
    (hij : i < j) :
    Block.Exchange (D.restricted E v t b i) (D.restricted E v t b j)
      (D.transition E v t b i j) := by
  have hc := h.through b
  have hn : measure v t 1 = 1 := h.norm
  refine MatrixUnit.exchange (h.cov.cut _) ?_ hn ?_ (fun _ ↦ rfl)
  · intro p k hk l hl r
    obtain ⟨q,rfl⟩ := reduceBy_surjective (D.character E v t b) p
    have e : D.grade k.val < D.grade l.val := by
      rw [(D.mem_row.mp ((D.through b).mem_part.mp hk)).1,
        (D.mem_row.mp ((D.through b).mem_part.mp hl)).1]
      exact hij
    rw [measure_apply,Module.End.mul_apply,← hc.compress h.cov q k l,h.lower q _ _ e,
      map_zero,map_zero]
  intro p r
  change t (r (principalTrace ((D.through b).matrix E) ((D.through b).part (D.rowSet i false)) p v)) = t (r v) * t (principalTrace ((D.through b).matrix E) ((D.through b).part (D.rowSet i false)) p v)
  obtain ⟨q,rfl⟩ := reduceBy_surjective (D.character E v t b) p
  rw [← hc.restrict_trace h.cov (D.row_through hi false) q]
  have he := h.scalar i false q
  dsimp only at he
  rw [he,map_smul,map_smul,map_smul,h.norm,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

/-- Both lower and upper endpoints may be internal to the datum.
Surjectivity of the polynomial reduction removes the blocks above
the interval without any condition on their spectra. -/
theorem InitialData.interval (h : D.InitialData E v t u) {s : ℝ} (hab : a ≤ b)
    (ha : (D.localBlock E v t a).Boundary s)
    (hb : ∀ k, a < k → k ≤ b → (D.localBlock E v t k).Above s) :
    ∃ p : ℝ[X],
      0 < t (contraction E (D.rowSet a false) (D.rowSet a true) p p v) ∧
      ∀ i j, a ≤ i → i ≤ j → j ≤ b →
        0 ≤ t (contraction E (D.rowSet i false) (D.rowSet j true) p p v) := by
  letI : LocallyFiniteOrder κ := Fintype.toLocallyFiniteOrder
  have he (i) (hi : i ∈ Icc a b) (j) (hj : j ∈ Icc a b) (hij : i < j) :=
    h.exchange (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 hij
  obtain ⟨f,hf,h₀⟩ := Block.interval_trace (D := D.localBlock E v t)
    (B := D.restricted E v t b) (mem_Icc.mpr ⟨le_rfl,hab⟩)
    (fun _ h' ↦ (mem_Icc.mp h').1) ha
    (fun k hk h' ↦ hb k h' (mem_Icc.mp hk).2) (fun _ hi ↦ h.restricted hi)
    (D.transition E v t b) he (fun _ _ _ ↦ rfl)
  obtain ⟨p,rfl⟩ := reduceBy_surjective (D.character E v t b) f
  refine ⟨p,?_,?_⟩
  · rw [(h.through b).restrict_return h.cov (D.row_through hab false) (D.row_through hab true)]
    exact hf
  intro i j hi hij hj
  rw [(h.through b).restrict_return h.cov (D.row_through (hij.trans hj) false)
    (D.row_through hj true)]
  exact h₀ i (mem_Icc.mpr ⟨hi,hij.trans hj⟩) j
    (mem_Icc.mpr ⟨hi.trans hij,hj⟩) hij

end Decomposition

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
