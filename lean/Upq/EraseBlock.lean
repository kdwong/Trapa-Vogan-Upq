import Upq.UpperAverage

/-! # Restriction to the annihilator of the upper Lie algebra -/

noncomputable section
open Finset
namespace Upq.Kernel
variable {p n m r : ℕ}

def eraseUpper (X : Mat p n) : Mat p n
  | .inl _, .inl _ => 0
  | i,j => X i j

theorem erase_twice (X : Mat p n) : eraseUpper (eraseUpper X) = eraseUpper X := by
  ext i j
  cases i <;> cases j <;> rfl

theorem erase_direction (a b : Fin p) (X : Mat p n) (t : ℂ) :
    eraseUpper (X + t • direction (.inl a) (.inl b) X) =
      eraseUpper X + t • direction (.inl a) (.inl b) (eraseUpper X) := by
  ext i j
  cases i <;> cases j <;>
    simp [eraseUpper,direction_entry]

theorem Homogeneous.erase {f : Mat p n → ℂ} (hf : Homogeneous r f) :
    Homogeneous r (fun X ↦ f (eraseUpper X)) := by
  induction hf with
  | constant c => exact .constant c
  | entry i j =>
    cases i <;> cases j <;> first | exact .entry _ _ | exact .zero _
  | zero d => exact .zero d
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

theorem PBW.erase_invariant {u : UEA p n} (h : u ∈ PBW.level r) (hu : FixedUpper ad u)
    (a b : Fin p) (X : Mat p n) :
    HasDerivAt (fun t : ℂ ↦ PBW.symbol r u (eraseUpper (X + t • direction (.inl a) (.inl b) X))) 0 0 := by
  have he := PBW.equivariant h (.inl a) (.inl b) (eraseUpper X)
  simp only [erase_direction]
  simpa only [hu a b,map_zero,Pi.zero_apply] using he

end Upq.Kernel
