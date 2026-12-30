import AlgebraicFPP.SpectralCompactCovariance

/-! The two definite rows of a block and its partial traces. -/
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

structure Rows (I : Type) (n m : ℕ) where
  equiv : (Fin n ⊕ Fin m) ≃ I

namespace Rows

variable (L : Rows I n m)

def src (i : Fin n) : I := L.equiv (.inl i)
def dst (i : Fin m) : I := L.equiv (.inr i)
def swap : Rows I m n := ⟨(Equiv.sumComm _ _).trans L.equiv⟩

@[simp] theorem swap_src (i : Fin m) : L.swap.src i = L.dst i := rfl
@[simp] theorem swap_dst (i : Fin n) : L.swap.dst i = L.src i := rfl

@[simp] theorem src_eq {i j : Fin n} : L.src i = L.src j ↔ i = j := by simp [src]
@[simp] theorem dst_eq {i j : Fin m} : L.dst i = L.dst j ↔ i = j := by simp [dst]
@[simp] theorem src_ne (i : Fin n) (j : Fin m) : L.src i ≠ L.dst j := by simp [src,dst]
@[simp] theorem dst_ne (i : Fin m) (j : Fin n) : L.dst i ≠ L.src j := (L.src_ne j i).symm

def sources : Finset I := univ.image L.src
def targets : Finset I := univ.image L.dst

@[simp] theorem src_mem (i : Fin n) : L.src i ∈ L.sources := mem_image_of_mem _ (mem_univ _)
@[simp] theorem dst_mem (i : Fin m) : L.dst i ∈ L.targets := mem_image_of_mem _ (mem_univ _)
@[simp] theorem src_out (i : Fin n) : L.src i ∉ L.targets := by simp [targets]
@[simp] theorem dst_out (i : Fin m) : L.dst i ∉ L.sources := by simp [sources]

theorem sum_rows {W : Type} [AddCommMonoid W] (f : I → W) :
    (∑ i, f i) = (∑ i, f (L.src i)) + ∑ j, f (L.dst j) := by
  rw [← Equiv.sum_comp L.equiv f,Fintype.sum_sum_type]
  rfl

theorem sum_src {W : Type} [AddCommMonoid W] (f : I → W) :
    (∑ i ∈ L.sources, f i) = ∑ i, f (L.src i) :=
  sum_image (fun _ _ _ _ h ↦ L.src_eq.mp h)

theorem sum_dst {W : Type} [AddCommMonoid W] (f : I → W) :
    (∑ i ∈ L.targets, f i) = ∑ i, f (L.dst i) :=
  sum_image (fun _ _ _ _ h ↦ L.dst_eq.mp h)

end Rows

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
