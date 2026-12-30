import ClassicalFPP.ParabolicPairConjugation
import ClassicalFPP.ParabolicHermitian

noncomputable section

open Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal) (hB : AlgebraicPointsSeparate B) (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "d" => Z.action.comp Q.oppositeLeviProjection
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic d
local notation "W" => Q.oppositeInducedPair Z
local notation "γW" => Q.ambientPairConjugation hP
local notation "γZ" => Q.leviPairConjugation hP
local notation "δ" => Q.compactLeviCoordinateConjugation hP
local notation "Wh" => Representations.restrictedHermitianDual W γW hB Q.ambient_preservesBracket
local notation "Zh" => Representations.restrictedHermitianDual Z γZ hB Q.levi_preservesBracket
local notation "evW" => Representations.restrictedHermitianEvaluation W γW hB Q.ambient_preservesBracket
local notation "evZ" => Representations.restrictedHermitianEvaluation Z γZ hB Q.levi_preservesBracket
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

private def evaluateGenerator : (Wh).V →ₗ[ℂ] FullHermitianDual Z.V where
  toFun f := (evW f).comp j
  map_add' f g := LinearMap.ext fun v ↦ LinearMap.congr_fun ((evW).map_add f g) (j v)
  map_smul' a f := LinearMap.ext fun v ↦ LinearMap.congr_fun ((evW).map_smul a f) (j v)

private theorem generator_atPoint (p : Points) (v : Z.V) :
    atPoint p.ofConv (W).coaction (j v) = j (atPoint p.ofConv Z.coaction v) := by
  rw [Q.oppositeInducedPair_coaction]
  exact atPoint_natural p.ofConv j (Q.oppositeGenerator_rational Z) v

private theorem evaluateGenerator_point (p : Points) (f : (Wh).V) (v : Z.V) :
    Q.evaluateGenerator hP hB Z (atPoint p.ofConv (Wh).coaction f) v =
      Q.evaluateGenerator hP hB Z f (atPoint ((δ).point p⁻¹).ofConv Z.coaction v) := by
  change evW (atPoint p.ofConv (Wh).coaction f) (j v) =
    evW f (j (atPoint ((δ).point p⁻¹).ofConv Z.coaction v))
  calc
    _ = evW f (atPoint ((δ).point p⁻¹).ofConv (W).coaction (j v)) :=
      Representations.restrictedHermitianDual_atPoint W γW hB Q.ambient_preservesBracket p f (j v)
    _ = _ := congrArg (evW f) (Q.generator_atPoint Z ((δ).point p⁻¹) v)

/-- Restriction to the inducing vectors takes rational Hermitian functionals to rational
Hermitian functionals on the Levi coefficient. -/
def rationalHermitianCounit : (Wh).V →ₗ[ℂ] (Zh).V := by
  letI := (Wh).coaction
  letI := (Zh).coaction
  exact (Representations.restrictedHermitianLift Z γZ hB (Wh).coaction Q.levi_preservesBracket
    (Q.evaluateGenerator hP hB Z) (Q.evaluateGenerator_point hP hB Z)).toLinearMap

@[simp] theorem rationalHermitianCounit_evaluation (f : (Wh).V) (v : Z.V) :
    evZ (Q.rationalHermitianCounit hP hB Z f) v = evW f (j v) :=
  Representations.restrictedHermitianLift_evaluation Z γZ hB (Wh).coaction Q.levi_preservesBracket
    (Q.evaluateGenerator hP hB Z) (Q.evaluateGenerator_point hP hB Z) f v

private theorem generator_conjugateAction (x : Q.q) (v : Z.V) :
    (W).action ((γW).lie (x : 𝔤)) (j v) = j (Z.action ((γZ).lie (Q.projection x)) v) := by
  let y : Q.oppositeParabolic :=
    ⟨(γW).lie (x : 𝔤), Q.conjugation_mem_oppositeParabolic x.property⟩
  have hx : (⟨complexificationConjugation g₀ (y : 𝔤),
      Q.conjugation_mem_parabolic y.property⟩ : Q.q) = x :=
    Subtype.ext (complexificationConjugation_involutive g₀ (x : 𝔤))
  have he := Q.projection_conjugation y
  rw [hx] at he
  have hy : Q.oppositeLeviProjection y = (γZ).lie (Q.projection x) := by
    change Q.oppositeLeviProjection y = Q.leviConjugation (Q.projection x)
    rw [he, Q.leviConjugation_involutive]
  change UniversalEnvelopingAlgebra.ι ℂ (y : 𝔤) • j v = _
  rw [compactLieInducedGenerator_intertwines, LieHom.comp_apply, hy]

theorem rationalHermitianCounit_intertwines :
    Representations.IntertwinesRestriction Q.q.incl LinearMap.id Wh (Q.inflateParabolic Zh)
      (Q.rationalHermitianCounit hP hB Z) := by
  let F := Q.rationalHermitianCounit hP hB Z
  let := (Wh).coaction
  let := (Zh).coaction
  refine ⟨?_, ?_⟩
  · intro x f
    apply Representations.restrictedHermitianEvaluation_injective Z γZ hB Q.levi_preservesBracket
    apply LinearMap.ext
    intro v
    change evZ (F ((Wh).action (x : 𝔤) f)) v = evZ ((Zh).action (Q.projection x) (F f)) v
    calc
      _ = evW ((Wh).action (x : 𝔤) f) (j v) := Q.rationalHermitianCounit_evaluation hP hB Z _ _
      _ = -evW f ((W).action ((γW).lie (x : 𝔤)) (j v)) :=
        Representations.restrictedHermitianDual_action_apply W γW hB Q.ambient_preservesBracket _ _ _
      _ = -evW f (j (Z.action ((γZ).lie (Q.projection x)) v)) :=
        congrArg (fun z ↦ -evW f z) (Q.generator_conjugateAction hP Z x v)
      _ = -evZ (F f) (Z.action ((γZ).lie (Q.projection x)) v) :=
        congrArg Neg.neg (Q.rationalHermitianCounit_evaluation hP hB Z _ _).symm
      _ = _ := (Representations.restrictedHermitianDual_action_apply Z γZ hB Q.levi_preservesBracket _ _ _).symm
  · unfold inflateParabolic
    rw [Representations.inflate_coact]
    exact (Representations.restrictedHermitianLift Z γZ hB (Wh).coaction Q.levi_preservesBracket
      (Q.evaluateGenerator hP hB Z) (Q.evaluateGenerator_point hP hB Z)).map_coact.symm

/-- The rational Hermitian dual of opposite induction maps to parabolic coinduction of the
rational Hermitian dual of the coefficient. The map is characterized by its counit. -/
theorem existsUnique_rationalHermitianComparison (M : Representations.{u} Q.ambientPair)
    (hM : Representations.IsCoinduced Q.q.incl (Q.inflateParabolic Zh) M) :
    ∃ e : M.V →ₗ[ℂ] (Zh).V, ∃! F : (Wh).V →ₗ[ℂ] M.V,
      (Wh).Intertwines M F ∧ e.comp F = Q.rationalHermitianCounit hP hB Z := by
  obtain ⟨e, _, h⟩ := hM
  exact ⟨e, h Wh _ (Q.rationalHermitianCounit_intertwines hP hB Z)⟩

end ClassicalFPP.ProperThetaStableParabolic
