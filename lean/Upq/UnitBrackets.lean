import Upq.FlagCoordinates
import Mathlib.Tactic.Module

/-! # Matrix commutators in the paired coordinates -/

noncomputable section
open ClassicalFPP
namespace Upq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The commutator, regarded as a bilinear map. -/
def commutator : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V →ₗ[ℂ] Module.End ℂ V :=
  LinearMap.mul ℂ _ - (LinearMap.mul ℂ _).flip

theorem commutator_apply (A B : Module.End ℂ V) (v : V) :
    commutator A B v = A (B v) - B (A v) := rfl

theorem commutator_eq {A B C : Module.End ℂ V} (h : commutator A B = C) (v : V) :
    A (B v) = B (A v) + C v := by
  rw [← h,commutator_apply]
  abel

theorem unit_bracket {E : Compact.Action p q V} (h : TensorPair.MatrixUnits E)
    (i j k l : Index p q) : commutator (E i j) (E k l) =
    (if j = k then E i l else 0) - (if i = l then E k j else 0) := by
  ext v
  rw [commutator_apply,h,LinearMap.sub_apply]
  split_ifs <;> rfl

end Upq
