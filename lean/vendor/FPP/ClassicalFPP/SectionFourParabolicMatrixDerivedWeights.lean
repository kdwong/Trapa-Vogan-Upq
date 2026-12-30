import ClassicalFPP.SectionFourParabolicMatrixLifts

/-! The derived Levi Weyl group permutes the weights of its actual defining matrix factor. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (n : ℕ) (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)

/-- The coordinate weights of the defining factor restricted to the actual derived Cartan. -/
def productMatrixDerivedCoordinateWeight (i : Fin n) : Module.Dual ℂ Q.leviDerivedCartan :=
  (matrixDiagonalEntry n i).comp (r.toLinearMap.comp Q.leviDerivedCartanInclusion.toLinearMap)

variable {S : Type*} [LieRing S] [LieAlgebra ℂ S]
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

include hr

/-- Every Weyl element of the actual semisimple derived Levi permutes the
coordinate weights of its defining general linear factor. No signed permutation
of the ambient symplectic coordinates occurs in this assertion. -/
theorem productMatrixDerivedWeyl_coordinate_permutation
    (w : Q.leviDerivedPositiveCartan.rootSystem.weylGroup) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      RootPairing.Equiv.weightHom Q.leviDerivedPositiveCartan.rootSystem w.val
        (productMatrixDerivedCoordinateWeight Q n r i) =
          productMatrixDerivedCoordinateWeight Q n r (σ i) := by
  let pr : Q.l →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ :=
    (LieHom.fst ℂ _ _).comp e.symm.toLieHom
  let d := pr.comp Q.leviDerived.incl
  letI : LieRingModule Q.leviDerived (Fin n → ℂ) :=
    LieRingModule.compLieHom (Fin n → ℂ) d
  letI : LieModule ℂ Q.leviDerived (Fin n → ℂ) :=
    LieModule.compLieHom (Fin n → ℂ) d
  have hb (i : Fin n) (H : Q.leviDerivedCartan) :
      ⁅(H : Q.leviDerived), (Pi.basisFun ℂ (Fin n)) i⁆ =
        productMatrixDerivedCoordinateWeight Q n r i H • (Pi.basisFun ℂ (Fin n)) i := by
    have he : pr ((H : Q.leviDerived) : Q.l) =
        (r (Q.leviDerivedCartanInclusion H)).val :=
      (DFunLike.congr_fun hr (Q.leviDerivedCartanInclusion H)).symm
    change pr ((H : Q.leviDerived) : Q.l) *ᵥ (Pi.basisFun ℂ (Fin n)) i = _
    rw [he, ← (r (Q.leviDerivedCartanInclusion H)).property.diagonal_diag]
    ext j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst j
      simp only [Pi.basisFun_apply, Pi.single_eq_same, mul_one]
      rfl
    · simp [Pi.basisFun_apply, Pi.single_apply, hji]
  exact exists_perm_of_cartan_weight_basis_weyl Q.leviDerivedCartan
    Q.leviDerivedPositiveCartan.rootBase w (Pi.basisFun ℂ (Fin n))
    (productMatrixDerivedCoordinateWeight Q n r) hb

end ClassicalFPP.SectionFour
