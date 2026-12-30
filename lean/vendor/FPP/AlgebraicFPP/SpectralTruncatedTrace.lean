import SharedGK.Modules.Basic
import AlgebraicFPP.SpectralInitialCharacter

/-! The traces below a fixed upper endpoint. -/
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
local instance : LocallyFiniteOrder κ := Fintype.toLocallyFiniteOrder
namespace Decomposition
variable (D : Decomposition I κ)
variable (E : Matrix I I (Module.End ℝ Y)) (v : Y) (t : Y →ₗ[ℝ] ℝ)

def restricted (b k : κ) : Block :=
  traceBlock ((D.through b).matrix E)
    ((D.through b).part (D.rowSet k false)) ((D.through b).part (D.rowSet k true)) v t

def transition (b i j : κ) :=
  pairing ((D.through b).matrix E) ((D.through b).part (D.rowSet i false))
    ((D.through b).part (D.rowSet j true)) (measure v t)

variable {D E v t} {u : Y →ₗ[ℝ] ℝ} {a b i j : κ}

theorem InitialData.restrict (h : D.InitialData E v t u) (hi : i ≤ b) :
    D.measured E v t i = (D.restricted E v t b i).reduction (D.character E v t b) :=
  (h.through b).restrict_block h.cov (D.row_through hi false) (D.row_through hi true) t

theorem InitialData.split (h : D.InitialData E v t u) (hi : i ∈ Icc a b) :
    D.character E v t i = D.character E v t b +
      (Block.higherTrace (D.restricted E v t b) (Icc a b) i).comp
        (reduceBy (D.character E v t b)) := by
  obtain ⟨hai,hib⟩ := mem_Icc.mp hi
  have e : (univ.filter (fun j ↦ i < j)) =
      (univ.filter (fun j ↦ b < j)) ∪ ((Icc a b).filter fun j ↦ i < j) := by
    ext j
    simp only [mem_union,mem_filter,mem_univ,true_and,mem_Icc]
    constructor
    · intro h'
      rcases le_or_gt j b with hj|hj
      · exact .inr ⟨⟨hai.trans h'.le,hj⟩,h'⟩
      exact .inl hj
    rintro (h'|⟨_,h'⟩)
    · exact hib.trans_lt h'
    exact h'
  have hd : Disjoint (univ.filter (fun j ↦ b < j)) ((Icc a b).filter fun j ↦ i < j) :=
    disjoint_left.mpr fun _ hm hn ↦ (mem_filter.mp hm).2.not_ge
      (mem_Icc.mp (mem_filter.mp hn).1).2
  unfold character Block.higherTrace
  rw [e,sum_union hd]
  apply congrArg (_ + ·)
  apply LinearMap.ext
  intro p
  rw [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.sum_apply]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [h.restrict (mem_Icc.mp (mem_filter.mp hj).1).2,Block.reduction_trace]
  rfl

theorem reduction_injective (t : ℝ[X] →ₗ[ℝ] ℝ) :
    Function.Injective (fun B : Block ↦ B.reduction t) := by
  intro A B e
  apply block_ext
  · intro p
    obtain ⟨q,rfl⟩ := reduceBy_surjective t p
    exact congrArg (fun F : Block ↦ F.src q) e
  · intro p
    obtain ⟨q,rfl⟩ := reduceBy_surjective t p
    exact congrArg (fun F : Block ↦ F.dst q) e
  intro p
  obtain ⟨q,rfl⟩ := reduceBy_surjective t p
  exact congrArg (fun F : Block ↦ F.square q) e

theorem InitialData.restricted (h : D.InitialData E v t u) (hi : i ∈ Icc a b) :
    D.restricted E v t b i = (D.localBlock E v t i).reduction
      (Block.higherTrace (D.restricted E v t b) (Icc a b) i) := by
  apply reduction_injective (D.character E v t b)
  have e := h.reduction i
  rw [h.restrict (mem_Icc.mp hi).2,h.split hi,Block.reduction_add] at e
  exact e

end Decomposition

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
