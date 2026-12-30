import AlgebraicFPP.UnitaryPairedTrace
import AlgebraicFPP.UnitaryBorelSpan

/-! Definite matrix units in the unitary Levi and their commutation relations. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant

variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

/-- A matrix unit between definite summands of a single block of
the inducing Levi, in the original Lie algebra. -/
def definiteUnit (s t : ℂ) (i j : Fin (r)) : Q.levi :=
  ⟨Q.splitCoordinates.symm ((a₀).unit s t i j),by
    rw [Q.split_levi_iff,Q.splitCoordinates.apply_symm_apply]
    intro u v h
    apply unit_off
    by_cases e : (Q.order u).1 = k
    · exact .inr (fun he ↦ h (e.trans he.symm))
    exact .inl e⟩

theorem split_definiteUnit (s t : ℂ) (i j : Fin (r)) :
    Q.splitCoordinates (Q.definiteUnit k s t i j).val = (a₀).unit s t i j :=
  Q.splitCoordinates.apply_symm_apply _

theorem definiteUnit_compact {s : ℂ} (hs : s*s = 1) (i j : Fin (r)) :
    ∃ D, Q.leviPair.inclusion D = Q.definiteUnit k s s i j := by
  rw [Q.compact_split_iff,Q.split_definiteUnit]
  exact compact_unit d Q.order k hs i j

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
