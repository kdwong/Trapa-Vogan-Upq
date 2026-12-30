import ClassicalFPP.RationalInjectives
import ClassicalFPP.RationalCoinduction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.Representations

universe a g v

variable {A : Type a} {𝔤 : Type g} [CommRing A] [Bialgebra ℂ A]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {P : GKCoordinates A 𝔤} [P.Presentation]

private structure InjectiveEmbedding (X : Representations.{max a g v} P) where
  I : Representations.{max a g v} P
  i : X.V →ₗ[ℂ] I.V
  injectiveObject : I.IsInjective
  intertwines : X.Intertwines I i
  injectiveMap : Function.Injective i

private def chosenEmbedding (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (X : Representations.{max a g v} P) : InjectiveEmbedding X :=
  Classical.choice (by
    obtain ⟨I, i, hI, h, hi⟩ := exists_injective_embedding.{a, g, v} X
    exact ⟨⟨I, i, hI, h, hi⟩⟩)

private abbrev InjectiveEmbedding.image {X : Representations.{max a g v} P} (E : InjectiveEmbedding X) :
    E.I.StableSubmodule :=
  stableImage E.intertwines

private abbrev InjectiveEmbedding.cokernel {X : Representations.{max a g v} P} (E : InjectiveEmbedding X) :
    Representations.{max a g v} P :=
  E.image.quotientGK

/-- An injective resolution obtained by embedding each successive cokernel
into an injective joint module. -/
def algebraicInjectiveResolution (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (X : Representations.{max a g v} P) : InjectiveResolution X := by
  let C : ℕ → Representations.{max a g v} P :=
    Nat.rec (motive := fun _ ↦ Representations.{max a g v} P) X (fun _ Y ↦ (chosenEmbedding.{a, g, v} hP Y).cokernel)
  let E (n : ℕ) : InjectiveEmbedding (P := P) (C n) :=
    chosenEmbedding.{a, g, v} (P := P) hP (C n)
  let i (n : ℕ) : (C n).V →ₗ[ℂ] (E n).I.V := (E n).i
  let d (n : ℕ) : (E n).I.V →ₗ[ℂ] (E (n + 1)).I.V :=
    (E (n + 1)).i.comp (E n).image.projection
  have hker (n : ℕ) : LinearMap.ker (d n) = LinearMap.range (i n) := by
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr (E (n + 1)).injectiveMap)]
    let _ := (E n).I.coaction
    let _ := (C n).coaction
    change LinearMap.ker (E n).image.carrier.carrier.mkQ = _
    rw [Submodule.ker_mkQ]
    exact TauCeti.Comodule.Hom.range_toSubmodule (toComoduleHom (E n).intertwines)
  have hrange (n : ℕ) : LinearMap.range (d n) = LinearMap.range (i (n + 1)) := by
    apply LinearMap.range_comp_of_range_eq_top
    let _ := (E n).I.coaction
    exact (E n).image.carrier.carrier.range_mkQ
  exact
    { term := fun n ↦ (E n).I
      d := d
      intertwines := fun n ↦ intertwines_comp (E (n + 1)).intertwines (E n).image.projection_intertwines
      square_zero := fun n ↦ LinearMap.range_le_ker_iff.mp ((hrange n).trans (hker (n + 1)).symm).le
      augmentation := (E 0).i
      augmentation_intertwines := (E 0).intertwines
      augmentation_injective := (E 0).injectiveMap
      exact_zero := (hker 0).symm
      exact_succ := fun n ↦ (hrange n).trans (hker (n + 1)).symm
      injective := fun n ↦ (E n).injectiveObject }

/-- The derived Zuckerman object exists for an arbitrary coefficient module.
The choice of the parabolic plays no role in the construction. -/
theorem exists_derived_of_resolution {B : Type*} [CommRing B] [Bialgebra ℂ B]
    {Q : GKCoordinates B 𝔤} [Q.Presentation] {M : Representations.{max a g v} Q}
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (r : A →ₗ[ℂ] B)
    (I : InjectiveResolution M) (n : ℕ) :
    ∃ X : Representations.{max a g v} P, IsDerivedZuckerman r n M X := by
  let N (j : ℕ) := (I.term j).zuckermanModule.{a, max g v} hP r
  let e (j : ℕ) := (I.term j).zuckermanCounit.{a, max g v} hP r
  have h (j : ℕ) : IsZuckerman r (I.term j) (N j) (e j) :=
    (I.term j).isZuckerman_zuckermanModule.{a, max g v} hP r
  exact ⟨_, isDerivedZuckerman_of_resolution I N e h n⟩

end ClassicalFPP.Representations

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{max a g v} Q.leviPair)

private theorem exists_induced_of_derived (n : ℕ) (T : Representations.{max a g v} Q.parabolicPair)
    (M : Representations.{max a g v} Q.ambientPair) (hT : Q.IsNormalizedInflation Z T)
    (hM : Representations.IsCoinduced Q.q.incl T M)
    (h : ∃ X : Representations.{max a g v} P.pairCoordinates,
      Representations.IsDerivedZuckerman Q.restriction.toCoalgHom.toLinearMap n M X) :
    ∃ X : Representations.{max a g v} P.pairCoordinates, Q.IsCohomologicallyInduced n Z X := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X, T, M, hT, hM, hX⟩

/-- The normalized cohomologically induced module exists in every degree. -/
theorem exists_isCohomologicallyInduced (n : ℕ) :
    ∃ X : Representations.{max a g v} P.pairCoordinates, Q.IsCohomologicallyInduced n Z X :=
  Q.exists_induced_of_derived.{a, g, v} Z n (Q.normalizedParabolic Z)
    (Q.normalizedCoinduced.{a, g, v} Z) (Q.normalizedParabolic_isNormalizedInflation Z)
    (Q.normalizedCoinduced_isCoinduced.{a, g, v} Z)
    (Representations.exists_derived_of_resolution.{a, g, v}
      (P := P.pairCoordinates) (Q := Q.ambientPair) (M := Q.normalizedCoinduced.{a, g, v} Z)
      P.preservesBracket Q.restriction.toCoalgHom.toLinearMap
      ((Q.normalizedCoinduced.{a, g, v} Z).algebraicInjectiveResolution.{a, g, v}
        Q.ambient_preservesBracket) n)

end ClassicalFPP.ProperThetaStableParabolic
