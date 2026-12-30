import ClassicalFPP.SectionFiveQuaternionicCompactness
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.SectionFiveQuaternionicCompactConnected
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.FiniteCoefficientHopf

/-! Real-point separation and invariant positive forms for the original compact factor. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme WithConv
open Langlands.ClassicalAndExceptionalGroups ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped TensorProduct CategoryTheory.MonObj
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "A₀" => quaternionicCompactCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] A₀

private local instance quaternionicRealCoordinateFree : Module.Free ℝ A₀ :=
  Module.Free.of_divisionRing ℝ A₀
private local instance quaternionicRealCoordinateFlat : Module.Flat ℝ A₀ := Module.Flat.of_free

/-- Smoothness descends from the original complex symplectic coordinate algebra. -/
theorem quaternionicCompactRealCoordinate_smooth : Algebra.Smooth ℝ A₀ := by
  have h : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (symplecticCoordinateAlgebra ℂ r)))) :=
    symplecticGroupScheme_smooth ℂ r
  have ha : (algebraMap ℂ (symplecticCoordinateAlgebra ℂ r)).Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  letI : Algebra.Smooth ℂ (symplecticCoordinateAlgebra ℂ r) :=
    (RingHom.smooth_algebraMap).mp ha
  letI : Algebra.Smooth ℂ A :=
    Algebra.Smooth.of_equiv (quaternionicCompactSymplecticHopfEquiv r).toAlgEquiv
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat ℂ

theorem quaternionicCompactRealCoordinate_isDomain : IsDomain A₀ := by
  letI : IsDomain A := isDomain_of_connected_algebraicPointsSeparate
    (quaternionicCompactAlgebraicPointsSeparate r) (quaternionicCompactCoordinate_connected r)
  exact Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℝ] A)
    (Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap ℝ ℂ)))

/-- The original real points separate their real coordinate functions. -/
theorem quaternionicCompactRealPoint_separating (a b : A₀)
    (h : ∀ p : A₀ →ₐ[ℝ] ℝ, p a = p b) : a = b := by
  letI := quaternionicCompactRealCoordinate_smooth r
  letI := quaternionicCompactRealCoordinate_isDomain r
  apply sub_eq_zero.mp
  exact eq_zero_of_forall_realAlgHom_of_smooth
    (1 : WithConv (A₀ →ₐ[ℝ] ℝ)).ofConv (a - b)
    (fun p ↦ by rw [map_sub, h p, sub_self])

theorem quaternionicCompactRealPoints_separating :
    SeparatingPointFamily (fun p : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ p) :=
  (complexPointFamily_separating_iff (fun p : A₀ →ₐ[ℝ] ℝ ↦ p)).mpr
    (quaternionicCompactRealPoint_separating r)

/-- A positive invariant Hermitian form satisfies the full algebraic
conjugate-pair identity, for every complex point of the original group. -/
theorem quaternionicCompact_exists_positive_algebraic_form
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ A V) :
    ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ k : WithConv (A →ₐ[ℂ] ℂ), ∀ v w,
        p (atPoint ((CoordinateConjugation.complexification A₀).point k).ofConv c v)
          (atPoint k.ofConv c w) = p v w) ∧
      ∀ v, v ≠ 0 → 0 < (p v v).re := by
  obtain ⟨p, hs, hi, hp⟩ := quaternionicCompact_exists_positive_invariant_form r c
  have hreal (k : A₀ →ₐ[ℝ] ℝ) (v w : V) :
      p (atPoint (complexPoint A₀ k) c v) (atPoint (complexPoint A₀ k) c w) = p v w := by
    have hk := hi ((Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)) (toConv k)) v w
    simpa only [CompactRealPoints.pointHom_apply, MulEquiv.symm_apply_apply] using hk
  exact ⟨p, hs, hermitian_at_complexPoints_of_realPoints c p
    (quaternionicCompactRealPoints_separating r) hreal
    (quaternionicCompactAlgebraicPointsSeparate r), hp⟩

end ClassicalFPP.SectionFive
