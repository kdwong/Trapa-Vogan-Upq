import ClassicalFPP.SectionFourCompactFactorEvaluation

noncomputable section
open Matrix TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local irreducible] compactFactorForwardCoordinateHom compactFactorReverseCoordinateHom

private theorem compactFactor_matrix_inverse {I A C : Type*} [Semiring A] [Semiring C]
    [Algebra ℂ A] [Algebra ℂ C] (M : Matrix I I A) (N : Matrix I I C)
    (f : A →ₐ[ℂ] C) (g : C →ₐ[ℂ] A) (hf : M.map f = N) (hg : N.map g = M) :
    M.map (g.comp f) = M.map (AlgHom.id ℂ A) := by
  ext i j
  change g (f (M i j)) = M i j
  exact (congrArg g (congrFun (congrFun hf i) j)).trans (congrFun (congrFun hg i) j)

variable (p q : ℕ) (a : ℝ) (ha : 0 < a)
local notation "Op" => coordinateHopfAlgebra ℂ p
local notation "Oq" => coordinateHopfAlgebra ℂ q
local notation "T" => Op ⊗[ℂ] Oq
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a

theorem compactFactorForward_comp_reverse :
    (compactFactorForwardCoordinateHom p q a ha).comp (compactFactorReverseCoordinateHom p q a) =
      AlgHom.id ℂ B := by
  apply compactLeviBlockCoordinate_ext (p + q) (compactFactorSignedLevel p q a) B
  exact compactFactor_matrix_inverse
    (compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val
    (compactFactorProductUnit p q).val (compactFactorReverseCoordinateHom p q a)
    (compactFactorForwardCoordinateHom p q a ha)
    (compactFactorReverseCoordinateHom_matrix p q a) (compactFactorForwardCoordinateHom_matrix p q a ha)

theorem compactFactorReverse_comp_forward :
    (compactFactorReverseCoordinateHom p q a).comp (compactFactorForwardCoordinateHom p q a ha) =
      AlgHom.id ℂ T := by
  apply Algebra.TensorProduct.ext
  · apply coordinateHopfAlgebra_algHom_ext ℂ p
    intro i j
    rw [← genericMatrix_apply]
    change compactFactorReverseCoordinateHom p q a
      (compactFactorForwardCoordinateHom p q a ha
        (genericMatrix ℂ p i j ⊗ₜ[ℂ] (1 : Oq))) = genericMatrix ℂ p i j ⊗ₜ[ℂ] (1 : Oq)
    have hf := congrFun (congrFun (compactFactorForwardCoordinateHom_top p q a ha) i) j
    have hr := congrFun (congrFun (compactFactorReverseCoordinateHom_top p q a ha) i) j
    change compactFactorForwardCoordinateHom p q a ha
      (genericMatrix ℂ p i j ⊗ₜ[ℂ] (1 : Oq)) = (compactFactorTopGeneralLinear p q a ha).val i j at hf
    change compactFactorReverseCoordinateHom p q a ((compactFactorTopGeneralLinear p q a ha).val i j) =
      genericMatrix ℂ p i j ⊗ₜ[ℂ] (1 : Oq) at hr
    exact (congrArg (compactFactorReverseCoordinateHom p q a) hf).trans hr
  · apply coordinateHopfAlgebra_algHom_ext ℂ q
    intro i j
    rw [← genericMatrix_apply]
    change compactFactorReverseCoordinateHom p q a
      (compactFactorForwardCoordinateHom p q a ha
        ((1 : Op) ⊗ₜ[ℂ] genericMatrix ℂ q i j)) = (1 : Op) ⊗ₜ[ℂ] genericMatrix ℂ q i j
    have hf := congrFun (congrFun (compactFactorForwardCoordinateHom_bottom p q a ha) i) j
    have hr := congrFun (congrFun (compactFactorReverseCoordinateHom_bottom p q a ha) i) j
    change compactFactorForwardCoordinateHom p q a ha
      ((1 : Op) ⊗ₜ[ℂ] genericMatrix ℂ q i j) = (compactFactorBottomGeneralLinear p q a ha).val i j at hf
    change compactFactorReverseCoordinateHom p q a ((compactFactorBottomGeneralLinear p q a ha).val i j) =
      (1 : Op) ⊗ₜ[ℂ] genericMatrix ℂ q i j at hr
    exact (congrArg (compactFactorReverseCoordinateHom p q a) hf).trans hr

/-- The actual original compact Levi at levels a and -a has the full
general-linear product coordinate algebra, including both inverse determinants. -/
def compactFactorCoordinateEquiv : T ≃ₐ[ℂ] B :=
  AlgEquiv.ofAlgHom (compactFactorForwardCoordinateHom p q a ha)
    (compactFactorReverseCoordinateHom p q a)
    (compactFactorForward_comp_reverse p q a ha) (compactFactorReverse_comp_forward p q a ha)

end ClassicalFPP.SectionFour
