import AlgebraicFPP.SpectralTraceBlock

/-! Restriction of the two diagonal traces and of their return product. -/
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

namespace Cut

variable (J : Cut I)

def part (S : Finset I) : Finset (↥J.axes) := univ.filter (fun i ↦ i.val ∈ S)

@[simp] theorem mem_part {S : Finset I} {i : ↥J.axes} :
    i ∈ J.part S ↔ i.val ∈ S := by simp [part]

theorem sum_part {S : Finset I} (hs : S ⊆ J.axes) {W : Type} [AddCommMonoid W] (g : I → W) :
    (∑ i ∈ S, g i) = ∑ i ∈ J.part S, g i.val := by
  symm
  refine sum_bij (fun i _ ↦ i.val) (fun _ hi ↦ (J.mem_part.mp hi))
    (fun _ _ _ _ e ↦ Subtype.ext e) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨⟨i,hs hi⟩,J.mem_part.mpr hi,rfl⟩

variable {J} {E : Matrix I I (Module.End ℝ Y)} {v : Y} {t : ℝ[X] →ₗ[ℝ] ℝ} {S T : Finset I}

theorem Initial.restrict_trace (h : J.Initial E t v) (he : Covariant E E)
    (hs : S ⊆ J.axes) (p : ℝ[X]) :
    principalTrace E S p v =
      principalTrace (J.matrix E) (J.part S) (reduceBy t p) v := by
  rw [principalTrace,principalTrace,LinearMap.sum_apply,LinearMap.sum_apply,J.sum_part hs]
  exact sum_congr rfl fun i _ ↦ h.compress he p i i

theorem Initial.restrict_return (h : J.Initial E t v) (he : Covariant E E)
    (hs : S ⊆ J.axes) (hu : T ⊆ J.axes) (p q : ℝ[X]) :
    contraction E S T p q v =
      contraction (J.matrix E) (J.part S) (J.part T) (reduceBy t p) (reduceBy t q) v := by
  simp only [contraction,LinearMap.sum_apply,Module.End.mul_apply]
  rw [J.sum_part hs]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [J.sum_part hu]
  exact sum_congr rfl fun j _ ↦ h.compress_product he p q i j j i

theorem Initial.restrict_block (h : J.Initial E t v) (he : Covariant E E)
    (hs : S ⊆ J.axes) (hu : T ⊆ J.axes) (f : Y →ₗ[ℝ] ℝ) :
    traceBlock E S T v f =
      (traceBlock (J.matrix E) (J.part S) (J.part T) v f).reduction t := by
  apply block_ext
  · exact fun p ↦ congrArg f (h.restrict_trace he hs p)
  · exact fun p ↦ congrArg f (h.restrict_trace he hu p)
  exact fun p ↦ congrArg f (h.restrict_return he hs hu p p)

end Cut

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
