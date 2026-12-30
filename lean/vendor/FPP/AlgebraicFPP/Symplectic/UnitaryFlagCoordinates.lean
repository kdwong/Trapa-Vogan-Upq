import AlgebraicFPP.Symplectic.FlagBasis

/-! The compact coordinate ideals after reversal of the two flags. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open UnitaryCompactCoordinates
local notation "W" => (flagElement p q : UnitaryMatrixLie p q)
local notation "π" => reverseRows p q

open private ClassicalFPP.SectionFour.unitaryBlockDiagonal_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

def flagCoordinates (C : UnitaryMatrixCoordinates F) :=
  innerCoordinateEquiv R.separates C.flagPoint

theorem flagCoordinates_point (C : UnitaryMatrixCoordinates F) (k : Kpts) :
    pointPullback C.flagCoordinates.toBialgHom k = C.flagPoint * k * C.flagPoint⁻¹ :=
  innerCoordinateEquiv_point R.separates C.flagPoint k

private theorem inner_twice {G : Type} [Group G] (p k : G) (hp : p⁻¹ = p) :
    p * (p * k * p⁻¹) * p⁻¹ = k := by
  have hh : p * p = 1 := (congrArg (p * ·) hp).symm.trans (mul_inv_cancel p)
  rw [hp,← mul_assoc p (p * k),← mul_assoc p p,hh,one_mul,mul_assoc,hh,mul_one]

theorem flagCoordinates_involutive (C : UnitaryMatrixCoordinates F) :
    Function.Involutive C.flagCoordinates := by
  intro x
  apply R.separates
  intro f
  let k : Kpts := toConv f
  let u := pointPullback (F := ℂ) C.flagCoordinates.toBialgHom
  have ht : u (u k) = k := by
    change pointPullback C.flagCoordinates.toBialgHom
      (pointPullback C.flagCoordinates.toBialgHom k) = k
    rw [C.flagCoordinates_point,C.flagCoordinates_point]
    exact inner_twice C.flagPoint k C.flag_inv
  exact congrArg (fun t : Kpts ↦ t.ofConv x) ht

theorem flagCoordinates_compact (C : UnitaryMatrixCoordinates F) (k : Kpts) :
    C.compactCoordinateMatrix.map (pointPullback C.flagCoordinates.toBialgHom k).ofConv =
      W * C.compactCoordinateMatrix.map k.ofConv * W := by
  rw [C.flagCoordinates_point,unitaryCompactCoordinateMatrix_eval,
    unitaryCompactCoordinateMatrix_eval,C.flag_inv]
  simp only [WithConv.toConv_ofConv,map_mul,C.point_flag,
    Prod.fst_mul,Prod.snd_mul,Matrix.GeneralLinearGroup.coe_mul]
  rw [← flagElement_rows]
  rw [ClassicalFPP.SectionFour.unitaryBlockDiagonal_mul,
    ClassicalFPP.SectionFour.unitaryBlockDiagonal_mul]

theorem flagCoordinates_entry (C : UnitaryMatrixCoordinates F) (i j : Fin (p+q)) :
    C.flagCoordinates (C.compactCoordinateMatrix i j) =
      C.compactCoordinateMatrix (π i) (π j) := by
  apply R.separates
  intro k
  exact (congrArg (fun T : M ↦ T i j) (C.flagCoordinates_compact (toConv k))).trans
    (flagElement_both _ _ _)

namespace BlockInductionCoordinates

theorem flagCoordinates_split (i j : Fin (p+q)) :
    C.flagCoordinates (C.splitCompactMatrix Q.dualBasis i j) =
      C.splitCompactMatrix Q.splitBasis i j := by
  apply R.separates
  intro f
  let k : Kpts := toConv f
  have he : (C.splitCompactMatrix Q.dualBasis).map
      (pointPullback C.flagCoordinates.toBialgHom k).ofConv =
      (C.splitCompactMatrix Q.splitBasis).map k.ofConv := by
    rw [unitarySplitCompactMatrix_eval,unitarySplitCompactMatrix_eval,
      C.flagCoordinates_compact,Q.dualBasis_matrix]
  exact congrArg (fun T : M ↦ T i j) he

def dualRestriction := Q.restriction.comp C.flagCoordinates.toBialgHom

theorem dualRestriction_onto : Function.Surjective Q.dualRestriction :=
  Q.restriction_surjective.comp C.flagCoordinates.surjective

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
