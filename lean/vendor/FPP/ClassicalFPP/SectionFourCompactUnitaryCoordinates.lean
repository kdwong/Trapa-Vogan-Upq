import ClassicalFPP.SectionFourCompactFoldedFactor
import ClassicalFPP.UnitaryMatrixCoordinates

noncomputable section
open Matrix WithConv TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (p q : ℕ)
local notation "Op" => coordinateHopfAlgebra ℂ p
local notation "Oq" => coordinateHopfAlgebra ℂ q
local notation "T" => Op ⊗[ℂ] Oq
local notation "G" => Matrix.GeneralLinearGroup (Fin p) ℂ × Matrix.GeneralLinearGroup (Fin q) ℂ

def compactUnitaryProductPoints : WithConv (T →ₐ[ℂ] ℂ) →* G :=
  ((pointsMulEquiv (R := ℂ) (A := ℂ) p).toMonoidHom.comp
      (BialgHom.mapDomain (TauCeti.Bialgebra.TensorProduct.includeLeft (H₁ := Op) (H₂ := Oq)))).prod
    ((pointsMulEquiv (R := ℂ) (A := ℂ) q).toMonoidHom.comp
      (BialgHom.mapDomain (TauCeti.Bialgebra.TensorProduct.includeRight (H₁ := Op) (H₂ := Oq))))

theorem compactUnitaryProductPoints_top (f : WithConv (T →ₐ[ℂ] ℂ)) (i j : Fin p) :
    ((compactUnitaryProductPoints p q f).1).val i j =
      f.ofConv (genericMatrix ℂ p i j ⊗ₜ[ℂ] (1 : Oq)) := by
  change f.ofConv (TauCeti.Bialgebra.TensorProduct.includeLeft (H₁ := Op) (H₂ := Oq)
    (genericMatrix ℂ p i j)) = _
  rw [TauCeti.Bialgebra.TensorProduct.includeLeft_apply]

theorem compactUnitaryProductPoints_bottom (f : WithConv (T →ₐ[ℂ] ℂ)) (i j : Fin q) :
    ((compactUnitaryProductPoints p q f).2).val i j =
      f.ofConv ((1 : Op) ⊗ₜ[ℂ] genericMatrix ℂ q i j) := by
  change f.ofConv (TauCeti.Bialgebra.TensorProduct.includeRight (H₁ := Op) (H₂ := Oq)
    (genericMatrix ℂ q i j)) = _
  rw [TauCeti.Bialgebra.TensorProduct.includeRight_apply]

theorem compactUnitaryProductPoints_injective : Function.Injective (compactUnitaryProductPoints p q) := by
  intro f g hfg
  apply WithConv.ofConv_injective
  apply Algebra.TensorProduct.ext
  · apply coordinateHopfAlgebra_algHom_ext ℂ p
    intro i j
    rw [← genericMatrix_apply]
    have h := congrArg (fun x : G ↦ x.1.val i j) hfg
    rw [compactUnitaryProductPoints_top, compactUnitaryProductPoints_top] at h
    exact h
  · apply coordinateHopfAlgebra_algHom_ext ℂ q
    intro i j
    rw [← genericMatrix_apply]
    have h := congrArg (fun x : G ↦ x.2.val i j) hfg
    rw [compactUnitaryProductPoints_bottom, compactUnitaryProductPoints_bottom] at h
    exact h

theorem compactUnitaryProductPoints_surjective : Function.Surjective (compactUnitaryProductPoints p q) := by
  rintro ⟨A, D⟩
  let f : T →ₐ[ℂ] ℂ := Algebra.TensorProduct.lift
    (generalLinearToPoint (R := ℂ) p A).ofConv (generalLinearToPoint (R := ℂ) q D).ofConv
    (fun _ _ ↦ Commute.all _ _)
  refine ⟨toConv f, ?_⟩
  apply Prod.ext
  · apply Units.ext
    ext i j
    rw [compactUnitaryProductPoints_top]
    change f (genericMatrix ℂ p i j ⊗ₜ[ℂ] (1 : Oq)) = A.val i j
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, genericMatrix_apply]
    exact generalLinearToPoint_apply (R := ℂ) p A i j
  · apply Units.ext
    ext i j
    rw [compactUnitaryProductPoints_bottom]
    change f ((1 : Op) ⊗ₜ[ℂ] genericMatrix ℂ q i j) = D.val i j
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, genericMatrix_apply]
    exact generalLinearToPoint_apply (R := ℂ) q D i j

def compactUnitaryProductPointsEquiv : WithConv (T →ₐ[ℂ] ℂ) ≃* G :=
  MulEquiv.ofBijective (compactUnitaryProductPoints p q)
    ⟨compactUnitaryProductPoints_injective p q, compactUnitaryProductPoints_surjective p q⟩

variable (a : ℝ) (ha : 0 < a)
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a

/-- The actual original real compact Levi supplies the native unitary
compact coordinate structure, including its folded negative axes. -/
def originalFoldedUnitaryCompactCoordinates :
    UnitaryCompactCoordinates (compactFactorCoordinateAlgebra p q a) p q where
  coordinate := (compactFoldedFactorHopfEquiv p q a ha).symm.toAlgEquiv
  comul := CoalgHomClass.map_comp_comul (compactFoldedFactorHopfEquiv p q a ha).symm
  counit := CoalgHomClass.counit_comp (compactFoldedFactorHopfEquiv p q a ha).symm
  points := (compactFoldedFactorHopfEquiv p q a ha).mapDomainMulEquiv.trans
    (compactUnitaryProductPointsEquiv p q)
  topEvaluation := by
    intro f i j
    exact compactUnitaryProductPoints_top p q
      ((compactFoldedFactorHopfEquiv p q a ha).mapDomainMulEquiv f) i j
  bottomEvaluation := by
    intro f i j
    exact compactUnitaryProductPoints_bottom p q
      ((compactFoldedFactorHopfEquiv p q a ha).mapDomainMulEquiv f) i j

theorem originalFoldedUnitaryCompactCoordinates_top (i j : Fin p) :
    (originalFoldedUnitaryCompactCoordinates p q a ha).topEntry i j =
      (compactFactorTopGeneralLinear p q a ha).val i j :=
  congrFun (congrFun (compactFoldedFactorHopfEquiv_top p q a ha) i) j

theorem originalFoldedUnitaryCompactCoordinates_bottom (i j : Fin q) :
    (originalFoldedUnitaryCompactCoordinates p q a ha).bottomEntry i j =
      ((compactFactorBottomGeneralLinear p q a ha)⁻¹).val.transpose i j :=
  congrFun (congrFun (compactFoldedFactorHopfEquiv_bottom p q a ha) i) j

end ClassicalFPP.SectionFour
