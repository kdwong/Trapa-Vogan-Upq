import ClassicalFPP.ParabolicCompactHermitian
import ClassicalFPP.RationalHermitianForm
import ClassicalFPP.RationalOppositeHermitianAdjunction
import ClassicalFPP.RightCohomologicalFunctor
import ClassicalFPP.OppositeComparisonInjectivity

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)

open Representations

local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair L
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (Q.normalizedOppositeAction Z)
local notation "γL" => Q.leviPairConjugation hP
local notation "γI" => Q.ambientPairConjugation hP
local notation "Lh" => restrictedHermitianDual L γL hB Q.levi_preservesBracket
local notation "Ih" => restrictedHermitianDual I γI hB Q.ambient_preservesBracket
local notation "evL" => restrictedHermitianEvaluation L γL hB Q.levi_preservesBracket
local notation "eH" => Q.rationalHermitianCounit hP hB L
private abbrev oppositeCoefficient (V : Representations.{u} Q.leviPair) :
    (Q.oppositeInducedPair V).V →ₗ[ℂ] V.V := Q.comparisonCounit V
local notation "q" => Q.oppositeCoefficient L

/-- The map into the rational Hermitian dual defined by the normalized Levi form. -/
def normalizedLeviFormMap (b : Z.InvariantHermitianForm γL) : L ⟶ Lh :=
  let bL := Q.normalizedLeviInvariantHermitianForm Z hP b
  formToRestrictedHermitianDual L γL hB Q.levi_preservesBracket
    bL.toForm bL.lieInvariant bL.compactInvariant

local notation "Bmap" "(" b ")" => Q.normalizedLeviFormMap hP hB Z b

local notation "Hmap" "(" h ")" => formToRestrictedHermitianDual I γI hB Q.ambient_preservesBracket
  (InvariantHermitianForm.toForm h) (InvariantHermitianForm.lieInvariant h)
  (InvariantHermitianForm.compactInvariant h)

set_option maxHeartbeats 650000 in
/-- The Hermitian counit of the opposite form is the Levi form applied to the
parabolic comparison counit. -/
theorem normalizedOppositeHermitianMap_counit
    (b : Z.InvariantHermitianForm γL) (H : (I).InvariantHermitianForm γI)
    (hcoeff : ∀ (v : Z.V) (x : (I).V), H.toForm (j v) x = b.toForm v (q x)) :
    (eH).comp (linearMap (Hmap(H))) = (linearMap (Bmap(b))).comp q := by
  apply LinearMap.ext
  intro x
  apply restrictedHermitianEvaluation_injective L γL hB Q.levi_preservesBracket
  apply LinearMap.ext
  intro v
  change evL (eH (linearMap (Hmap(H)) x)) v = evL (linearMap (Bmap(b)) (q x)) v
  calc
    _ = restrictedHermitianEvaluation I γI hB Q.ambient_preservesBracket
        (linearMap (Hmap(H)) x) (j v) :=
      Q.rationalHermitianCounit_evaluation hP hB L _ v
    _ = H.toForm (j v) x :=
      formToRestrictedHermitianDual_evaluation I γI hB Q.ambient_preservesBracket
        H.toForm H.lieInvariant H.compactInvariant (j v) x
    _ = b.toForm v (q x) := hcoeff v x
    _ = _ := by
      let bL := Q.normalizedLeviInvariantHermitianForm Z hP b
      exact (formToRestrictedHermitianDual_evaluation L γL hB Q.levi_preservesBracket
        bL.toForm bL.lieInvariant bL.compactInvariant v (q x)).symm

private theorem inflate_comp_intertwines {X X' : Representations.{u} Q.leviPair}
    (a : X ⟶ X') (Y : Representations.{u} Q.ambientPair) (e : Y.V →ₗ[ℂ] X.V)
    (he : IntertwinesRestriction Q.q.incl LinearMap.id Y (Q.inflateParabolic X) e) :
    IntertwinesRestriction Q.q.incl LinearMap.id Y (Q.inflateParabolic X')
      ((linearMap a).comp e) := by
  have ha := morphism_intertwines a
  refine ⟨fun x y ↦ (congrArg (linearMap a) (he.1 x y)).trans
    (ha.1 (Q.projection x) (e y)), ?_⟩
  have h := he.2
  unfold inflateParabolic at h ⊢
  rw [inflate_coact] at h ⊢
  letI := Y.coaction
  letI := X.coaction
  letI := X'.coaction
  let u : TauCeti.Comodule.Hom ℂ B Y.V X.V := ⟨e, h.symm⟩
  let v : TauCeti.Comodule.Hom ℂ B X.V X'.V := ⟨linearMap a, ha.2.symm⟩
  exact (v.comp u).map_coact.symm

private theorem comparison_factorization
    (V U : Representations.{u} Q.leviPair) (N D M : Representations.{u} Q.ambientPair)
    (q₀ : N.V →ₗ[ℂ] V.V)
    (hq : IntertwinesRestriction Q.q.incl LinearMap.id N (Q.inflateParabolic V) q₀)
    (k : D.V →ₗ[ℂ] U.V)
    (hk : ∀ (Y : Representations.{u} Q.ambientPair) (f : Y.V →ₗ[ℂ] U.V),
      IntertwinesRestriction Q.q.incl LinearMap.id Y (Q.inflateParabolic U) f →
      ∃! g : Y.V →ₗ[ℂ] D.V, Y.Intertwines D g ∧ k.comp g = f)
    (a : V ⟶ U) (H : N ⟶ D) (hc : k.comp (linearMap H) = (linearMap a).comp q₀)
    (e : M.V →ₗ[ℂ] V.V)
    (he : IntertwinesRestriction Q.q.incl LinearMap.id M (Q.inflateParabolic V) e)
    (F : N ⟶ M) (hF : e.comp (linearMap F) = q₀) :
    ∃ G : M ⟶ D, k.comp (linearMap G) = (linearMap a).comp e ∧ F ≫ G = H := by
  obtain ⟨g, ⟨hg, heg⟩, _⟩ := hk M _ (Q.inflate_comp_intertwines a M e he)
  let G : M ⟶ D := ofMap g hg
  refine ⟨G, heg, ?_⟩
  obtain ⟨_, _, hu⟩ := hk N _ (Q.inflate_comp_intertwines a N q₀ hq)
  have heFG : k.comp (linearMap (F ≫ G)) = (linearMap a).comp q₀ := by
    rw [linearMap_comp, ← LinearMap.comp_assoc]
    change (k.comp g).comp (linearMap F) = _
    rw [heg, LinearMap.comp_assoc, hF]
  exact hom_ext ((hu _ ⟨morphism_intertwines (F ≫ G), heFG⟩).trans
    (hu _ ⟨morphism_intertwines H, hc⟩).symm)

set_option maxHeartbeats 850000 in
/-- The parabolic comparison followed by coinduction of the Levi form equals
the morphism given by the opposite Hermitian form. -/
theorem exists_normalizedOppositeHermitian_factorization
    (b : Z.InvariantHermitianForm γL) (H : (I).InvariantHermitianForm γI)
    (hcoeff : ∀ (v : Z.V) (x : (I).V), H.toForm (j v) x = b.toForm v (q x))
    (M : Representations.{u} Q.ambientPair) (e : M.V →ₗ[ℂ] (L).V)
    (he : IntertwinesRestriction Q.q.incl LinearMap.id M (Q.inflateParabolic L) e)
    (F : (I) ⟶ M) (hF : e.comp (linearMap F) = q) :
    ∃ G : M ⟶ Ih, (eH).comp (linearMap G) = (linearMap (Bmap(b))).comp e ∧ F ≫ G = Hmap(H) := by
  exact Q.comparison_factorization L Lh I Ih M q (Q.comparisonCounit_intertwines L)
    eH (Q.rationalHermitianCounit_isUniversal hP L hB) (Bmap(b)) (Hmap(H))
    (Q.normalizedOppositeHermitianMap_counit hP hB Z b H hcoeff) e he F hF

private abbrev normalizedCoinducedObject : Representations.{u} Q.ambientPair :=
  Q.normalizedCoinduced.{u, u, u} Z
local notation "C" => normalizedCoinducedObject Q Z
local notation "ε" => Q.normalizedCoinductionCounit Z

private def comparisonViaCounit (V : Representations.{u} Q.leviPair)
    (M : Representations.{u} Q.ambientPair) (e : M.V →ₗ[ℂ] V.V)
    (lift : ∀ (Y : Representations.{u} Q.ambientPair) (f : Y.V →ₗ[ℂ] V.V),
      IntertwinesRestriction Q.q.incl LinearMap.id Y (Q.inflateParabolic V) f →
      ∃! F : Y.V →ₗ[ℂ] M.V, Y.Intertwines M F ∧ e.comp F = f) :
    {F : Q.oppositeInducedPair V ⟶ M // e.comp (linearMap F) = Q.oppositeCoefficient V} := by
  let h := (lift (Q.oppositeInducedPair V) (Q.oppositeCoefficient V)
    (Q.comparisonCounit_intertwines V)).exists
  exact ⟨ofMap h.choose h.choose_spec.1, h.choose_spec.2⟩

/-- The parabolic comparison for the canonical normalized coinduced realization. -/
def normalizedOppositeToCoinduced : I ⟶ C :=
  (Q.comparisonViaCounit L C ε (Q.normalizedCoinduction_lift Z)).val

theorem normalizedOppositeToCoinduced_counit :
    (ε).comp (linearMap (Q.normalizedOppositeToCoinduced Z)) = q :=
  (Q.comparisonViaCounit L C ε (Q.normalizedCoinduction_lift Z)).property

/-- The canonical normalized parabolic comparison is injective on an
irreducible weakly good inducing module. -/
theorem normalizedOppositeToCoinduced_injective (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Function.Injective (linearMap (Q.normalizedOppositeToCoinduced Z)) := by
  let : Nontrivial (L).V := hZ.1
  exact Q.rationalComparison_injective.{u, u, u} L C
    (Q.normalizedOppositeInduced_isIrreducible Z hZ lam hgood hχ) ε _
    (morphism_intertwines _) (Q.normalizedOppositeToCoinduced_counit Z)

set_option maxHeartbeats 650000 in
/-- For the canonical normalized realization the factorization is the
comparison into coinduction followed by the coinduced Levi form. -/
theorem exists_normalizedOppositeHermitianComparison (b : Z.InvariantHermitianForm γL) :
    ∃ (H : (I).InvariantHermitianForm γI) (G : C ⟶ Ih),
      (eH).comp (linearMap G) = (linearMap (Bmap(b))).comp ε ∧
      Q.normalizedOppositeToCoinduced Z ≫ G =
        formToRestrictedHermitianDual I γI hB Q.ambient_preservesBracket
          H.toForm H.lieInvariant H.compactInvariant := by
  obtain ⟨H, hcoeff, _⟩ := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z hP b
  obtain ⟨G, hg, hf⟩ := Q.exists_normalizedOppositeHermitian_factorization hP hB Z b H hcoeff
    C ε (Q.normalizedCoinductionCounit_intertwines Z) (Q.normalizedOppositeToCoinduced Z)
    (Q.normalizedOppositeToCoinduced_counit Z)
  exact ⟨H, G, hg, hf⟩

end ClassicalFPP.ProperThetaStableParabolic
