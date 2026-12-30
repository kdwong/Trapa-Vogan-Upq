import ClassicalFPP.UnitaryMatrixCoordinates
import ClassicalFPP.SectionFourGeneralLinearEvaluation
import ClassicalFPP.SectionFourTangentDualNumbers
import ClassicalFPP.SectionFourCoordinateCurveDifferential

/-! Evaluation and tangent determination in the actual unitary compact coordinates. -/

noncomputable section
open Matrix TauCeti.GeneralLinear WithConv
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] {p q : ℕ}
  (C : UnitaryCompactCoordinates A₀ p q)

/-- The two generic coordinate matrices determine every algebra homomorphism. -/
theorem unitaryCompact_algHom_ext {R : Type*} [CommRing R] [Algebra ℂ R]
    {f g : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] R}
    (ht : ∀ i j, f (C.topEntry i j) = g (C.topEntry i j))
    (hb : ∀ i j, f (C.bottomEntry i j) = g (C.bottomEntry i j)) : f = g := by
  have he : f.comp C.coordinate.symm.toAlgHom = g.comp C.coordinate.symm.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply coordinateHopfAlgebra_algHom_ext ℂ p
      intro i j
      exact ht i j
    · apply coordinateHopfAlgebra_algHom_ext ℂ q
      intro i j
      exact hb i j
  apply AlgHom.ext
  intro a
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply] using
    AlgHom.congr_fun he (C.coordinate a)

/-- The full algebraic tangent is determined by its two entry matrices. -/
theorem unitaryCompact_tangent_ext
    {D E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)}
    (ht : ∀ i j, tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.topEntry i j) =
      tangentFunctional (ℂ ⊗[ℝ] A₀) E (C.topEntry i j))
    (hb : ∀ i j, tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.bottomEntry i j) =
      tangentFunctional (ℂ ⊗[ℝ] A₀) E (C.bottomEntry i j)) : D = E := by
  have he : tangentDualNumberPoint D = tangentDualNumberPoint E := by
    apply unitaryCompact_algHom_ext C
    · intro i j
      apply TrivSqZeroExt.ext
      · rfl
      · exact ht i j
    · intro i j
      apply TrivSqZeroExt.ext
      · rfl
      · exact hb i j
  apply algebraicTangent_ext
  intro a
  exact congrArg TrivSqZeroExt.snd (AlgHom.congr_fun he a)

/-- Evaluation of the original compact coordinate algebra at a pair of matrices. -/
def unitaryCompactMatrixPoint (g : UnitaryCompactMatrixGroup p q) :
    (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.lift (generalLinearComplexPoint p g.1).ofConv
    (generalLinearComplexPoint q g.2).ofConv (fun _ _ ↦ Commute.all _ _)).comp
      C.coordinate.toAlgHom

theorem unitaryCompactMatrixPoint_top (g : UnitaryCompactMatrixGroup p q) (i j : Fin p) :
    unitaryCompactMatrixPoint C g (C.topEntry i j) = g.1.val i j := by
  simp only [unitaryCompactMatrixPoint, UnitaryCompactCoordinates.topEntry,
    AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one, generalLinearComplexPoint_matrix]

theorem unitaryCompactMatrixPoint_bottom (g : UnitaryCompactMatrixGroup p q) (i j : Fin q) :
    unitaryCompactMatrixPoint C g (C.bottomEntry i j) = g.2.val i j := by
  simp only [unitaryCompactMatrixPoint, UnitaryCompactCoordinates.bottomEntry,
    AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, generalLinearComplexPoint_matrix]

theorem unitaryCompactMatrixPoint_points (g : UnitaryCompactMatrixGroup p q) :
    C.points (toConv (unitaryCompactMatrixPoint C g)) = g := by
  apply Prod.ext
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact (C.topEvaluation _ i j).trans (unitaryCompactMatrixPoint_top C g i j)
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact (C.bottomEvaluation _ i j).trans (unitaryCompactMatrixPoint_bottom C g i j)

theorem unitaryCompactMatrixPoint_one :
    unitaryCompactMatrixPoint C (1, 1) =
      (1 : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)).ofConv := by
  apply WithConv.toConv_injective
  apply C.points.injective
  rw [unitaryCompactMatrixPoint_points, map_one]
  rfl

/-- Smooth curves in both general linear factors evaluate every regular function smoothly. -/
theorem unitaryCompactMatrixPoint_curve_differentiable
    (γ : ℝ → Matrix.GeneralLinearGroup (Fin p) ℂ)
    (δ : ℝ → Matrix.GeneralLinearGroup (Fin q) ℂ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin p) (Fin p) ℂ) ∞ γ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin q) (Fin q) ℂ) ∞ δ)
    (a : ℂ ⊗[ℝ] A₀) :
    DifferentiableAt ℝ (fun t ↦ unitaryCompactMatrixPoint C (γ t, δ t) a) 0 := by
  change DifferentiableAt ℝ (fun t ↦
    Algebra.TensorProduct.lift (generalLinearComplexPoint p (γ t)).ofConv
      (generalLinearComplexPoint q (δ t)).ofConv (fun _ _ ↦ Commute.all _ _)
        (C.coordinate a)) 0
  induction C.coordinate a using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (differentiableAt_const (0 : ℂ))
  | add a b ha hb => simpa only [map_add, Pi.add_def] using ha.add hb
  | tmul a b =>
    simp only [Algebra.TensorProduct.lift_tmul]
    have ha : DifferentiableAt ℝ (fun t ↦ (generalLinearComplexPoint p (γ t)).ofConv a) 0 :=
      ((generalLinearComplexPoint_contMDiff p a).comp hγ).mdifferentiableAt
      (by simp) |>.differentiableAt
    have hb : DifferentiableAt ℝ (fun t ↦ (generalLinearComplexPoint q (δ t)).ofConv b) 0 :=
      ((generalLinearComplexPoint_contMDiff q b).comp hδ).mdifferentiableAt
      (by simp) |>.differentiableAt
    exact ha.mul hb

end ClassicalFPP.SectionFour
