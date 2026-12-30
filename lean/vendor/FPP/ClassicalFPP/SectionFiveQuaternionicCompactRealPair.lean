import ClassicalFPP.SectionFiveQuaternionicOriginalRealAdjoint
import ClassicalFPP.SectionFiveQuaternionicRealPointSeparation
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.CompactRealPoints

/-! The separating compact real points for the quaternionic pair. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option Elab.async false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "K[" r "]" => points ℝ (Spec (CommRingCat.of R[r])) ℝ

/-- The product of the original real compact factors separates regular
functions and consists of points fixed by the real conjugation. -/
theorem quaternionicCompactPair_real_points (p q : ℕ) :
    let κ := productPointHom R[p] R[q]
      (CompactRealPoints.pointHom R[p]) (CompactRealPoints.pointHom R[q])
    let conjPair := (originalQuaternionicSymplecticCartanPair p q).pairCoordinatesConjugation
      (originalQuaternionicSymplecticCartanPair_real p q)
    SeparatingPointFamily (B := ℂ ⊗[ℝ] (R[p] ⊗[ℝ] R[q])) (fun k ↦ (κ k).ofConv) ∧
      ∀ k, conjPair.coordinate.point (κ k) = κ k := by
  intro κ conjPair
  have hsepFactor (r : ℕ) : SeparatingPointFamily (B := ℂ ⊗[ℝ] R[r])
      (fun k : K[r] ↦ (CompactRealPoints.pointHom R[r] k).ofConv) := by
    intro a b hab
    apply quaternionicCompactRealPoints_separating r a b
    intro p
    let e := Spec.mapMulEquiv (R := ℝ) («S» := R[r]) (T := ℝ)
    let E (u : WithConv (R[r] →ₐ[ℝ] ℝ)) :=
      complexPoint R[r] u.ofConv a = complexPoint R[r] u.ofConv b
    have h : E (e.symm (e (WithConv.toConv p))) := hab (e (WithConv.toConv p))
    exact Eq.mp (congrArg E (e.symm_apply_apply (WithConv.toConv p))) h
  refine ⟨productPointHom_separating R[p] R[q] (CompactRealPoints.pointHom R[p])
    (CompactRealPoints.pointHom R[q]) (hsepFactor p) (hsepFactor q), ?_⟩
  intro k
  change (CoordinateConjugation.complexification
    (quaternionicCompactProductCoordinateAlgebra p q)).point (κ k) = κ k
  let r₁ (u : K[p]) : R[p] →ₐ[ℝ] ℝ :=
    ((Spec.mapMulEquiv (R := ℝ) («S» := R[p]) (T := ℝ)).symm u).ofConv
  let r₂ (u : K[q]) : R[q] →ₐ[ℝ] ℝ :=
    ((Spec.mapMulEquiv (R := ℝ) («S» := R[q]) (T := ℝ)).symm u).ofConv
  have hr := productPointHom_real R[p] R[q]
    (CompactRealPoints.pointHom R[p]) (CompactRealPoints.pointHom R[q])
    r₁ r₂ (fun _ ↦ rfl) (fun _ ↦ rfl) k.1 k.2
  have hk : κ k = WithConv.toConv (complexPoint (quaternionicCompactProductCoordinateAlgebra p q)
      (Algebra.TensorProduct.lift (r₁ k.1) (r₂ k.2) (fun _ _ ↦ Commute.all ..))) :=
    WithConv.ext hr
  rw [hk]
  exact complexificationConjugation_fixed_realPoint _

end ClassicalFPP.SectionFive
