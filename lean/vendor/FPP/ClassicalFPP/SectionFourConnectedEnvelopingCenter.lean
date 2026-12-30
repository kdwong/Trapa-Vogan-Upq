import ClassicalFPP.SectionFourOriginalRationalIntegration
import ClassicalFPP.RationalTangent
import ClassicalFPP.RationalPoints
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-! The connected original compact group fixes infinitesimally fixed rational
vectors, including central elements of an enveloping algebra with adjoint action. -/

noncomputable section
open Matrix LieAlgebra TauCeti.Comodule WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n

/-- No finite-dimensionality assumption on the rational representation is needed. -/
theorem originalCompact_fixed_of_tangent_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : TauCeti.Comodule ℂ A V) (v : V)
    (hv : ∀ D : AlgebraicGroupLieAlgebra ℂ A,
      LinearMap.tensorComponent (tangentFunctional A D) (d.coact v) = 0)
    (p : A →ₐ[ℂ] ℂ) : atPoint p d v = v := by
  letI := d
  letI : Module.Free ℂ A := Module.Free.of_divisionRing ℂ A
  letI : Module.Flat ℂ A := Module.Flat.of_free
  obtain ⟨N, hN, hvN⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem
    (R := ℂ) (C := A) v
  letI : Module.Finite ℂ N := hN
  letI := N.instComodule
  let w : N := ⟨v, hvN⟩
  have hw (D : AlgebraicGroupLieAlgebra ℂ A) :
      coactComponent (tangentFunctional A D) w = 0 := by
    apply Subtype.val_injective
    have h := differential_natural D N.subtype w
    change LinearMap.tensorComponent (tangentFunctional A D) (d.coact v) =
      (coactComponent (tangentFunctional A D) w).val at h
    exact h.symm.trans (hv D)
  letI := connectedSpace_generalLinearComplex n
  letI : Module ℝ N := Module.restrictScalars ℝ ℂ N
  letI : IsScalarTower ℝ ℂ N := IsScalarTower.restrictScalars ℝ ℂ N
  let ε := originalCompactGeneralLinearPoint n
  have hs := isSmoothFiniteRepresentation_of_coordinates
    𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ε
    (originalCompactGeneralLinearPoint_contMDiff n) N.instComodule
  have hfixed := fixed_of_finiteRepresentationDifferential_eq_zero inferInstance
    ((pointRepresentation N.instComodule).comp ε) hs w (fun X ↦ by
      rw [originalCompactFiniteDifferential_eq]
      exact hw (originalCompactAnalyticTangent n X))
  obtain ⟨g, hg⟩ := originalCompactGeneralLinearPoint_surjective n (toConv p)
  have he := congrArg Subtype.val (hfixed g)
  change (atPoint (ε g).ofConv N.instComodule w).val = v at he
  rw [hg] at he
  exact (atPoint_natural p N.subtype.toLinearMap N.subtype.map_coact w).trans he

/-- A rational adjoint coaction of the connected group fixes the full
enveloping centre, provided its actual differential consists of inner derivations. -/
theorem originalCompact_envelopingCenter_fixed
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (d : TauCeti.Comodule ℂ A g) (hd : EnvelopingCoaction.PreservesBracket d)
    (hder : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ∃ a : g,
      ∀ x : g, LinearMap.tensorComponent (tangentFunctional A D) (d.coact x) = ⁅a, x⁆)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) (p : A →ₐ[ℂ] ℂ) :
    atPoint p (EnvelopingCoaction.comodule d hd) z.val = z.val := by
  apply originalCompact_fixed_of_tangent_zero n (EnvelopingCoaction.comodule d hd)
  intro D
  obtain ⟨a, ha⟩ := hder D
  have h := EnvelopingCoaction.differential_adjoint d hd D a ha z.val
  change LinearMap.tensorComponent (tangentFunctional A D)
    ((EnvelopingCoaction.comodule d hd).coact z.val) = _ at h
  rw [h, (Subalgebra.mem_center_iff.mp z.property (UniversalEnvelopingAlgebra.ι ℂ a)), sub_self]

end ClassicalFPP.SectionFour
