import ClassicalFPP.ParabolicRationalInduction
import ClassicalFPP.RationalInducedPair

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups TauCeti.Comodule

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

private theorem ambient_differential :
    letI := Q.ambientPair.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : 𝔤),
      coactComponent (tangentFunctional B D) x = ⁅Q.ambientPair.inclusion D, x⁆ := by
  intro D x
  let _ := P.adjoint
  let r := Q.restriction.toCoalgHom.toLinearMap
  let t := tangentFunctional B D
  have hδ : Q.ambientPair.adjoint.coact x =
      TensorProduct.map LinearMap.id r (P.adjoint.coact x) := by
    rw [Q.ambient_adjoint, TauCeti.Comodule.corestrict_coact_apply]
  have ht : t.comp r = tangentFunctional A (Q.compactInclusion D) :=
    (Q.compact_differential D).symm
  change LinearMap.tensorComponent t (Q.ambientPair.adjoint.coact x) = _
  rw [hδ, LinearMap.tensorComponent_map, LinearMap.id_apply, ht]
  change coactComponent (tangentFunctional A (Q.compactInclusion D)) x = _
  rw [P.adjoint_differential, Q.ambient_inclusion]
  rfl

/-- The differentiated compact Levi adjoint action is the ambient Lie bracket. -/
theorem ambient_adjoint_differential (D : AlgebraicGroupLieAlgebra ℂ B) (x : 𝔤) :
    LinearMap.tensorComponent (tangentFunctional B D) (Q.ambientPair.adjoint.coact x) =
      ⁅Q.ambientPair.inclusion D, x⁆ :=
  Q.ambient_differential D x

theorem opposite_inclusion :
    Q.oppositeParabolic.incl.comp Q.oppositePair.inclusion = Q.ambientPair.inclusion := by
  apply LieHom.ext
  intro D
  exact congrArg (fun f : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ 𝔤 ↦ f D) Q.levi_inclusion

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- The algebraic joint module induced from the opposite parabolic. -/
abbrev oppositeInducedPair (Z : Representations.{v} Q.leviPair) :
    Representations.{max g v} Q.ambientPair :=
  RationalInduction.pairModule Q.oppositeParabolic Q.ambientPair Q.oppositePair
    (Q.inflateOpposite Z) Q.ambient_preservesBracket Q.oppositePair_adjoint
    Q.opposite_inclusion Q.ambient_differential

theorem oppositeInducedPair_coaction (Z : Representations.{v} Q.leviPair) :
    (Q.oppositeInducedPair Z).coaction = Q.oppositeInducedCoaction Z := by
  have e : (Q.oppositeInducedPair Z).coaction = RationalInduction.pairCoaction
      Q.oppositeParabolic Q.ambientPair Q.oppositePair (Q.inflateOpposite Z)
      Q.ambient_preservesBracket Q.oppositePair_adjoint :=
    (inferInstance : Q.ambientPair.Presentation).action_injective
      (Representations.action_coaction (Q.oppositeInducedPair Z))
  rw [e]
  unfold RationalInduction.pairCoaction oppositeInducedCoaction inflateOpposite
  congr 1
  exact Representations.inflate_coaction _ _ _ Z

theorem comparisonCounit_intertwines (Z : Representations.{max g v} Q.leviPair) :
    Representations.IntertwinesRestriction Q.q.incl LinearMap.id (Q.oppositeInducedPair Z)
      (Q.inflateParabolic Z) (Q.comparisonCounit Z) :=
  by
    refine ⟨Q.comparisonCounit_parabolic Z, ?_⟩
    unfold inflateParabolic Representations.coact
    rw [Representations.inflate_coaction, oppositeInducedPair_coaction]
    exact (Q.comparisonCounit_rational Z).symm

/-- The coefficient on the balanced quotient gives the induction–coinduction
comparison by the algebraic adjunction, for any coinduced realization. -/
theorem existsUnique_rationalComparison (Z : Representations.{max g v} Q.leviPair)
    (M : Representations.{max g v} Q.ambientPair)
    (hM : Representations.IsCoinduced Q.q.incl (Q.inflateParabolic Z) M) :
    ∃ e : M.V →ₗ[ℂ] Z.V,
      Representations.IntertwinesRestriction Q.q.incl LinearMap.id M (Q.inflateParabolic Z) e ∧
      ∃! F : (Q.oppositeInducedPair Z).V →ₗ[ℂ] M.V,
        (Q.oppositeInducedPair Z).Intertwines M F ∧ e.comp F = Q.comparisonCounit Z := by
  obtain ⟨e, h₁, h₂⟩ := hM
  exact ⟨e, h₁, h₂ _ _ (Q.comparisonCounit_intertwines Z)⟩

/-- The parabolic comparison is injective on the inducing space. -/
theorem rationalComparison_injective_on_inducingSpace
    (Z : Representations.{max g v} Q.leviPair) (M : Representations.{max g v} Q.ambientPair)
    (e : M.V →ₗ[ℂ] Z.V) (F : (Q.oppositeInducedPair Z).V →ₗ[ℂ] M.V)
    (hF : e.comp F = Q.comparisonCounit Z) :
    Function.Injective (fun z : Z.V ↦
      F (compactLieInducedGenerator Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection) z)) := by
  have he (z : Z.V) :
      e (F (compactLieInducedGenerator Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection) z)) = z :=
    (LinearMap.congr_fun hF _).trans (Q.comparisonCounit_generator Z z)
  intro z w h
  exact (he z).symm.trans ((congrArg e h).trans (he w))

end ClassicalFPP.ProperThetaStableParabolic
