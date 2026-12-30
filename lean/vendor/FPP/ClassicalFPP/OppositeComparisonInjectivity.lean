import ClassicalFPP.NormalizedOppositeIrreducibility
import ClassicalFPP.RationalCoinduction
import ClassicalFPP.PairSubquotients

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

section Comparison

variable (V : Representations.{max g v} Q.leviPair) (M : Representations.{max g v} Q.ambientPair)

local notation "I" => Q.oppositeInducedPair V
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (V.action.comp Q.oppositeLeviProjection)

/-- The parabolic comparison is injective when its source is irreducible and
the inducing coefficient is nonzero. -/
theorem rationalComparison_injective [Nontrivial V.V] (hI : (I).IsIrreducible)
    (e : M.V →ₗ[ℂ] V.V) (F : (I).V →ₗ[ℂ] M.V) (hf : (I).Intertwines M F)
    (hF : e.comp F = Q.comparisonCounit V) : Function.Injective F := by
  let _ := (I).coaction
  let S := Representations.stableKernel hf
  rcases hI.2 S.carrier S.stable with hS | hS
  · refine (LinearMap.ker_eq_bot).mp ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
    have hm : x ∈ S.carrier := LinearMap.mem_ker.mp hx
    simpa only [hS, TauCeti.Subcomodule.mem_bot] using hm
  · obtain ⟨v, hv⟩ := exists_ne (0 : V.V)
    let y : (I).V := j v
    have hy : y ∈ (⊤ : TauCeti.Subcomodule ℂ B (I).V) := TauCeti.Subcomodule.mem_top y
    have hg : y ∈ S.carrier := hS ▸ hy
    have hzero : F (j v) = 0 := hg
    have he := (LinearMap.congr_fun hF (j v)).trans (Q.comparisonCounit_generator V v)
    change e (F (j v)) = v at he
    rw [hzero, map_zero] at he
    exact False.elim (hv he.symm)

/-- The comparison from opposite induction into coinduction is an injection
whose composite with evaluation is the parabolic coefficient map. -/
abbrev HasInjectiveComparison : Prop :=
    ∃ (e : M.V →ₗ[ℂ] V.V) (F : (Q.oppositeInducedPair V).V →ₗ[ℂ] M.V),
      (Q.oppositeInducedPair V).Intertwines M F ∧
      e.comp F = Q.comparisonCounit V ∧ Function.Injective F

theorem hasInjectiveComparison_of_irreducible [Nontrivial V.V]
    (hI : (I).IsIrreducible)
    (hM : Representations.IsCoinduced Q.q.incl (Q.inflateParabolic V) M) :
    Q.HasInjectiveComparison V M := by
  obtain ⟨e, _, F, ⟨hf, hF⟩, _⟩ := Q.existsUnique_rationalComparison V M hM
  exact ⟨e, F, hf, hF, Q.rationalComparison_injective V M hI e F hf hF⟩

end Comparison

set_option maxHeartbeats 450000 in
/-- For an irreducible weakly good inducing module, the normalized comparison
obtained from the parabolic coinduction adjunction is injective. -/
theorem exists_injective_normalizedRationalComparison
    (Z : Representations.{max a g v} Q.leviPair) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Q.HasInjectiveComparison.{a, g, max a v} (Q.normalizedLevi Z)
      (Q.normalizedCoinduced.{a, g, v} Z) := by
  letI : Nontrivial (Q.normalizedLevi Z).V := hZ.1
  exact Q.hasInjectiveComparison_of_irreducible.{a, g, max a v} _ _
    (Q.normalizedOppositeInduced_isIrreducible Z hZ lam hgood hχ)
    (Q.normalizedCoinduced_isCoinduced.{a, g, v} Z)

end ClassicalFPP.ProperThetaStableParabolic
