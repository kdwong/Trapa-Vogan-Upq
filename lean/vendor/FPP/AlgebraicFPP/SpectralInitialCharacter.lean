import AlgebraicFPP.SpectralDecomposition

/-! The angular trace character on all the higher blocks. -/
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

def measured (k : κ) : Block := traceBlock E (D.rowSet k false) (D.rowSet k true) v t

def localBlock (k : κ) : Block :=
  traceBlock ((D.piece k).matrix E)
    ((D.piece k).part (D.rowSet k false)) ((D.piece k).part (D.rowSet k true)) v t

def character (k : κ) := Block.higherTrace (D.measured E v t) univ k

/-- The trace of either row acts by its angular value. -/
def ScalarAt (k : κ) : Prop :=
  ∀ r p, let z := principalTrace E (D.rowSet k r) p v
    z = t z • v

/-- The two normalized real functionals distinguish complex scalars
on the angular line. -/
structure InitialData (u : Y →ₗ[ℝ] ℝ) : Prop where
  cov : Covariant E E
  norm : t v = 1
  lower : ∀ (p : ℝ[X]) (i j : I), D.grade i < D.grade j → aeval E p i j v = 0
  line : ∀ k r p, let z := principalTrace E (D.rowSet k r) p v
    t z = u z → z = t z • v
  agree : ∀ k, D.localBlock E v t k = D.localBlock E v u k

variable {D E v t} {u : Y →ₗ[ℝ] ℝ}

theorem above_character {k : κ} (h : ∀ j, k < j → D.ScalarAt E v t j) (p : ℝ[X]) :
    principalTrace E (D.above k) p v = D.character E v t k p • v := by
  rw [principalTrace,D.sum_above k,LinearMap.sum_apply,character,Block.higherTrace,
    LinearMap.sum_apply,sum_smul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hs := h j (mem_filter.mp hj).2
  rw [D.sum_block,LinearMap.add_apply,Block.trace,LinearMap.add_apply,add_smul]
  exact congrArg₂ (· + ·) (hs false p) (hs true p)

theorem InitialData.on_piece (h : D.InitialData E v t u) {k : κ}
    (higher : ∀ j, k < j → D.ScalarAt E v t j) :
    (D.piece k).Initial E (D.character E v t k) v := by
  constructor
  · intro p i hi hi' j hj
    rw [D.mem_piece] at hj
    have e : D.grade i ≤ k := le_of_not_gt fun he ↦ hi' (D.mem_above.mpr he)
    apply h.lower p
    rw [hj]
    exact lt_of_le_of_ne e (fun he ↦ hi (D.mem_piece.mpr he))
  · intro i hi j hj
    have hl := h.lower X i j ((D.mem_piece.mp hi).trans_lt (D.mem_above.mp hj))
    rwa [aeval_X] at hl
  exact above_character higher

theorem InitialData.scalar (h : D.InitialData E v t u) (k : κ) :
    D.ScalarAt E v t k := by
  induction k using WellFoundedGT.induction with
  | ind k ih =>
    have hi := h.on_piece (k := k) ih
    have e : D.measured E v t k = D.measured E v u k := by
      unfold measured
      rw [hi.restrict_block h.cov (D.row_piece k false) (D.row_piece k true) t,
        hi.restrict_block h.cov (D.row_piece k false) (D.row_piece k true) u]
      exact congrArg (fun B : Block ↦ B.reduction (D.character E v t k)) (h.agree k)
    intro r p
    apply h.line
    cases r
    · exact congrArg (fun B : Block ↦ B.src p) e
    exact congrArg (fun B : Block ↦ B.dst p) e

theorem InitialData.reduction (h : D.InitialData E v t u) (k : κ) :
    D.measured E v t k = (D.localBlock E v t k).reduction (D.character E v t k) :=
  (h.on_piece (k := k) (fun j _ ↦ h.scalar j)).restrict_block h.cov
    (D.row_piece k false) (D.row_piece k true) t

theorem InitialData.through (h : D.InitialData E v t u) (k : κ) :
    (D.through k).Initial E (D.character E v t k) v := by
  constructor
  · intro p i hi hi'
    exact (hi' (D.mem_above.mpr (not_le.mp fun e ↦ hi (D.mem_through.mpr e)))).elim
  · intro i hi j hj
    have hl := h.lower X i j ((D.mem_through.mp hi).trans_lt (D.mem_above.mp hj))
    rwa [aeval_X] at hl
  exact above_character (fun j _ ↦ h.scalar j)

end Decomposition

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
