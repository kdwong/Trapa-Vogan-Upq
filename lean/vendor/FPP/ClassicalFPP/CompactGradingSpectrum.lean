import ClassicalFPP.CompactGrading
import ClassicalFPP.CompactLieHermitianConjugation
import ClassicalFPP.CompactOrthogonality
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

/-- The finite-dimensional spectral theorem with algebraic Hermitian-form hypotheses. -/
theorem hermitian_eigenspaces_eq_top
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : H.IsSymm)
    (hp : ∀ v, v ≠ 0 → 0 < (H v v).re) (T : Module.End ℂ V)
    (hT : ∀ v w, H (T v) w = H v (T w)) :
    (⨆ z : ℂ, T.eigenspace z) = ⊤ := by
  letI : InnerProductSpace.Core ℂ V := positiveHermitianCore H hs hp
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  have hsym : T.IsSymmetric := hT
  exact Submodule.orthogonal_eq_bot_iff.mp hsym.orthogonalComplement_iSup_eigenspaces_eq_bot

/-- A finite nonzero complex module has a nonzero eigenspace of maximal real eigenvalue. -/
theorem exists_maximal_real_eigenspace
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (T : Module.End ℂ V) :
    ∃ z : ℂ, T.eigenspace z ≠ ⊥ ∧ ∀ w : ℂ, z.re < w.re → T.eigenspace w = ⊥ := by
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image {z : ℂ | T.HasEigenvalue z}
    Complex.re T.finite_hasEigenvalue T.exists_eigenvalue
  refine ⟨z, hz, fun w hw ↦ ?_⟩
  by_contra h
  exact (not_le_of_gt hw) (hmax w h)

namespace ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hreal : P.AdjointDefinedOverReal)
  (T : Representations.{u} (P.compactLiePair hC))

/-- The prescribed compact grading element is negated by the original real conjugation. -/
theorem compactGrading_conjugation :
    (P.compactLiePairConjugation hC hreal).lie Q.compactGradingElement =
      -Q.compactGradingElement :=
  Subtype.ext Q.conjugation_grading

/-- The actual grading action is self-adjoint for the original invariant Hermitian form. -/
theorem compactType_grading_selfadjoint
    (H : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal)) (v w : T.V) :
    H.toForm (T.action Q.compactGradingElement v) w =
      H.toForm v (T.action Q.compactGradingElement w) := by
  simpa only [Q.compactGrading_conjugation hC hreal, map_neg, LinearMap.neg_apply, neg_neg]
    using H.lieInvariant Q.compactGradingElement v w

variable [FiniteDimensional ℂ T.V]

/-- The original compact type is spanned by eigenspaces of the actual grading action. -/
theorem compactType_grading_eigenspaces_eq_top
    (H : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ v : T.V, v ≠ 0 → 0 < (H.toForm v v).re) :
    (⨆ z : ℂ, (T.action Q.compactGradingElement).eigenspace z) = ⊤ :=
  hermitian_eigenspaces_eq_top H.toForm H.hermitian hp _
    (Q.compactType_grading_selfadjoint hC hreal T H)

/-- A nonzero original compact type has a maximal nonzero grading eigenspace. -/
theorem compactType_grading_maximalEigenspace [Nontrivial T.V] :
    ∃ z : ℂ, (T.action Q.compactGradingElement).eigenspace z ≠ ⊥ ∧
      ∀ w : ℂ, z.re < w.re → (T.action Q.compactGradingElement).eigenspace w = ⊥ :=
  exists_maximal_real_eigenspace _

end ProperThetaStableParabolic
end ClassicalFPP
