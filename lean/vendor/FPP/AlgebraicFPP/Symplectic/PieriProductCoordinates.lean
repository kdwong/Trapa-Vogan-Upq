import AlgebraicFPP.Symplectic.PieriPoints
import AlgebraicFPP.Symplectic.UnitaryCoordinateChange
import AlgebraicFPP.ProductPresentation
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.SectionFourCompactFactorSeparation
import ClassicalFPP.SectionFourPairConjugationTransport

/-! Evaluation of the two defining factors of the compact complexification. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open TauCeti.GeneralLinear

variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] {p q : ℕ}
    (C : UnitaryCompactCoordinates A₀ p q)

local notation "Aprod" => (A[p] ⊗[ℝ] A[q])
local notation "B" => ℂ ⊗[ℝ] A₀
local notation "e[" r "]" => lemma47NativeCompactHopfEquiv r
local notation "k[" r "]" => lemma47NativePointOfMatrixHom r

def productCoordinates : (B) ≃ₐc[ℂ] (ℂ ⊗[ℝ] Aprod) :=
  (C.coordinateHopf.trans (ABPTV.tensorBialgEquiv e[p] e[q])).trans
    (productCoordinateTensorBialgEquiv A[p] A[q])

local notation "φ" => productCoordinates C
local notation "ε" => productPointHom A[p] A[q] k[p] k[q]

private theorem product_entry (x : coordinateHopfAlgebra ℂ p) (y : coordinateHopfAlgebra ℂ q) :
    (φ) (C.coordinate.symm (x ⊗ₜ[ℂ] y)) = productCoordinateTensorEquiv A[p] A[q]
      (e[p] x ⊗ₜ[ℂ] e[q] y) := by
  change productCoordinateTensorBialgEquiv A[p] A[q]
    (ABPTV.tensorBialgEquiv e[p] e[q] (C.coordinate (C.coordinate.symm (x ⊗ₜ[ℂ] y)))) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

private theorem eval_entry (g : G[p]) (h : G[q])
    (x : coordinateHopfAlgebra ℂ p) (y : coordinateHopfAlgebra ℂ q) :
    ((ε) (g,h)).ofConv ((φ) (C.coordinate.symm (x ⊗ₜ[ℂ] y))) =
      (lemma47NativePointOfMatrix p g).ofConv (e[p] x) *
      (lemma47NativePointOfMatrix q h).ofConv (e[q] y) := by
  rw [product_entry, productPointHom_tmul]
  rfl

theorem product_point (g : G[p]) (h : G[q]) :
    ((ε) (g,h)).ofConv.comp (φ).toBialgHom.toAlgHom = (C.points.symm (g,h)).ofConv := by
  apply WithConv.toConv_injective
  apply C.points.injective
  change C.points (toConv (((ε) (g,h)).ofConv.comp (φ).toBialgHom.toAlgHom)) =
    C.points (C.points.symm (g,h))
  rw [C.points.apply_symm_apply]
  apply Prod.ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    rw [C.topEvaluation]
    exact (eval_entry C g h (genericMatrix ℂ p i j) 1).trans
      (by rw [map_one, map_one, mul_one, point_entry])
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [C.bottomEvaluation]
  exact (eval_entry C g h 1 (genericMatrix ℂ q i j)).trans
    (by rw [map_one, map_one, one_mul, point_entry])

include C in
theorem points_separate_product : AlgebraicPointsSeparate (B) :=
  algebraicPointsSeparate_algEquiv C.coordinate.symm (compactUnitaryProductAlgebraicPointsSeparate p q)

end ClassicalFPP.UnitaryPieri
