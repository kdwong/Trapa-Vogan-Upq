import ClassicalFPP.FullOppositeHermitianAdjunction
import ClassicalFPP.ParabolicRationalHermitianDual
import ClassicalFPP.NormalizedInductionUnique

noncomputable section

open Langlands.RealCoveringGroups TauCeti.Comodule WithConv CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal) (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "W" => Q.oppositeInducedPair Z
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection)
local notation "γW" => Q.ambientPairConjugation hP
local notation "γZ" => Q.leviPairConjugation hP
local notation "δ" => Q.compactLeviCoordinateConjugation hP
local notation "dual" =>
  fullHermitianDualAction (Representations.action W) (PairConjugation.lie γW) (PairConjugation.bracket γW)
local notation "d" => Q.parabolicHermitianDualAction Z.action
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

private def precompose (A : Module.End ℂ (W).V) : Module.End ℂ (FullHermitianDual (W).V) where
  toFun s := s.comp A
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

section PointEquivariance

variable (Y : Representations.{u} Q.ambientPair)
  (f : Y.V →ₗ[ℂ] FullHermitianDual Z.V)
  (hLie : ∀ (x : Q.q) (y : Y.V),
    f (Y.action (x : ℂ ⊗[ℝ] g₀) y) = Q.parabolicHermitianDualAction Z.action x (f y))
  (hPoints : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (y : Y.V) (v : Z.V),
    f (atPoint p.ofConv Y.coaction y) v =
      f y (atPoint ((Q.compactLeviCoordinateConjugation hP).point p⁻¹).ofConv Z.coaction v))

include hPoints in
/-- An enveloping lift of an equivariant map to the full Levi Hermitian dual respects the point actions. -/
theorem fullOppositeHermitianLift_atPoint (p : Points) (y : Y.V) (w : (W).V) :
    Q.fullOppositeHermitianLift Z Y.action f hLie (atPoint p.ofConv Y.coaction y) w =
      Q.fullOppositeHermitianLift Z Y.action f hLie y
        (atPoint ((δ).point p⁻¹).ofConv (W).coaction w) := by
  let L : Y.V →ₗ[ℂ] FullHermitianDual (W).V := Q.fullOppositeHermitianLift Z Y.action f hLie
  let q := (δ).point p
  let A := atPoint p.ofConv Y.coaction
  let C := atPoint q.ofConv (W).coaction
  let F := (Q.precompose Z C).comp (L.comp A)
  have hF (x : 𝔤) (z : Y.V) : F (Y.action x z) = dual x (F z) := by
    apply LinearMap.ext
    intro t
    change L (A (Y.action x z)) (C t) = -L (A z) (C ((W).action ((γW).lie x) t))
    let x' := atPoint p.ofConv Q.ambientPair.adjoint x
    have hx : A (Y.action x z) = Y.action x' (A z) := Y.atPoint_action p.ofConv x z
    have hL : L (Y.action x' (A z)) = dual x' (L (A z)) :=
      Q.fullOppositeHermitianLift_action hP Z Y.action f hLie x' (A z)
    have hc : (W).action ((γW).lie x') (C t) = C ((W).action ((γW).lie x) t) := by
      have hp : (γW).lie x' = atPoint q.ofConv Q.ambientPair.adjoint ((γW).lie x) :=
        (γW).adjoint p x
      exact (congrArg (fun x ↦ (W).action x (C t)) hp).trans
        ((W).atPoint_action q.ofConv ((γW).lie x) t).symm
    calc
      _ = L (Y.action x' (A z)) (C t) := congrArg (fun z ↦ L z (C t)) hx
      _ = dual x' (L (A z)) (C t) := LinearMap.congr_fun hL (C t)
      _ = _ := congrArg (fun t ↦ -L (A z) t) hc
  have he (z : Y.V) (v : Z.V) : F z (j v) = f z v := by
    have hg : C (j v) = j (atPoint q.ofConv Z.coaction v) := by
      unfold C
      rw [Q.oppositeInducedPair_coaction]
      exact atPoint_natural q.ofConv j (Q.oppositeGenerator_rational Z) v
    change L (A z) (C (j v)) = f z v
    calc
      _ = L (A z) (j (atPoint q.ofConv Z.coaction v)) := congrArg (L (A z)) hg
      _ = f (A z) (atPoint q.ofConv Z.coaction v) :=
        Q.fullOppositeHermitianLift_generator Z Y.action f hLie _ _
      _ = f z v := by
        change f (atPoint p.ofConv Y.coaction z) (atPoint q.ofConv Z.coaction v) = _
        rw [hPoints p, (δ).point_inv]
        change f z (atPoint q⁻¹.ofConv Z.coaction (atPoint q.ofConv Z.coaction v)) = _
        rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  have hEq := Q.fullOppositeHermitianLift_unique hP Z Y.action f hLie hF he
  have h := LinearMap.congr_fun (LinearMap.congr_fun hEq y)
    (atPoint q⁻¹.ofConv (W).coaction w)
  change L (A y) (atPoint q.ofConv (W).coaction (atPoint q⁻¹.ofConv (W).coaction w)) =
    L y (atPoint q⁻¹.ofConv (W).coaction w) at h
  rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at h
  change L (A y) w = L y (atPoint ((δ).point p⁻¹).ofConv (W).coaction w)
  rw [(δ).point_inv]
  exact h

end PointEquivariance

variable (hB : AlgebraicPointsSeparate B)

local notation "Wh" => Representations.restrictedHermitianDual W γW hB Q.ambient_preservesBracket
local notation "Zh" => Representations.restrictedHermitianDual Z γZ hB Q.levi_preservesBracket
local notation "evW" => Representations.restrictedHermitianEvaluation W γW hB Q.ambient_preservesBracket
local notation "evZ" => Representations.restrictedHermitianEvaluation Z γZ hB Q.levi_preservesBracket
local notation "e" => Q.rationalHermitianCounit hP hB Z

/-- The rational Hermitian dual of opposite induction satisfies the algebraic
coinduction universal property, with restriction to inducing vectors as its counit. -/
theorem rationalHermitianCounit_isUniversal :
    ∀ (Y : Representations.{u} Q.ambientPair) (f : Y.V →ₗ[ℂ] (Zh).V),
      Representations.IntertwinesRestriction Q.q.incl LinearMap.id Y (Q.inflateParabolic Zh) f →
      ∃! F : Y.V →ₗ[ℂ] (Wh).V, Y.Intertwines Wh F ∧ (e).comp F = f := by
  intro Y f hf
  let fFull := (evZ).comp f
  have hLie (x : Q.q) (y : Y.V) : fFull (Y.action (x : 𝔤) y) = d x (fFull y) := by
    apply LinearMap.ext
    intro v
    exact (congrArg (fun z : (Zh).V ↦ evZ z v) (hf.1 x y)).trans
      (Representations.restrictedHermitianDual_action_apply Z γZ hB Q.levi_preservesBracket
        (Q.projection x) (f y) v)
  have hPoints (p : Points) (y : Y.V) (v : Z.V) :
      fFull (atPoint p.ofConv Y.coaction y) v =
        fFull y (atPoint ((δ).point p⁻¹).ofConv Z.coaction v) := by
    have hc : (f.rTensor B).comp Y.coact = (Zh).coact.comp f := by
      have heq := hf.2.symm
      unfold inflateParabolic at heq
      rw [Representations.inflate_coact] at heq
      exact heq
    exact (congrArg (fun z : (Zh).V ↦ evZ z v) (atPoint_natural p.ofConv f hc y).symm).trans
      (Representations.restrictedHermitianDual_atPoint Z γZ hB Q.levi_preservesBracket p (f y) v)
  let L : Y.V →ₗ[ℂ] FullHermitianDual (W).V := Q.fullOppositeHermitianLift Z Y.action fFull hLie
  have hL (p : Points) (y : Y.V) (w : (W).V) :
      L (atPoint p.ofConv Y.coaction y) w = L y (atPoint ((δ).point p⁻¹).ofConv (W).coaction w) :=
    Q.fullOppositeHermitianLift_atPoint hP Z Y fFull hLie hPoints p y w
  let := Y.coaction
  let := (Wh).coaction
  let F : Hom ℂ B Y.V (Wh).V :=
    Representations.restrictedHermitianLift W γW hB Y.coaction Q.ambient_preservesBracket L hL
  have he (y : Y.V) (w : (W).V) : evW (F y) w = L y w :=
    Representations.restrictedHermitianLift_evaluation W γW hB Y.coaction Q.ambient_preservesBracket L hL y w
  refine ⟨F.toLinearMap, ⟨⟨?_, F.map_coact.symm⟩, ?_⟩, ?_⟩
  · intro x y
    apply Representations.restrictedHermitianEvaluation_injective W γW hB Q.ambient_preservesBracket
    apply LinearMap.ext
    intro w
    change evW (F (Y.action x y)) w = evW ((Wh).action x (F y)) w
    calc
      _ = L (Y.action x y) w := he _ _
      _ = -L y ((W).action ((γW).lie x) w) :=
        LinearMap.congr_fun (Q.fullOppositeHermitianLift_action hP Z Y.action fFull hLie x y) w
      _ = -evW (F y) ((W).action ((γW).lie x) w) := congrArg Neg.neg (he _ _).symm
      _ = _ := (Representations.restrictedHermitianDual_action_apply W γW hB Q.ambient_preservesBracket x (F y) w).symm
  · apply LinearMap.ext
    intro y
    apply Representations.restrictedHermitianEvaluation_injective Z γZ hB Q.levi_preservesBracket
    apply LinearMap.ext
    intro v
    calc
      _ = evW (F y) (j v) := Q.rationalHermitianCounit_evaluation hP hB Z (F y) v
      _ = L y (j v) := he _ _
      _ = _ := Q.fullOppositeHermitianLift_generator Z Y.action fFull hLie y v
  · intro G hG
    let GFull := (evW).comp G
    have hGx (x : 𝔤) (y : Y.V) : GFull (Y.action x y) = dual x (GFull y) := by
      apply LinearMap.ext
      intro w
      exact (congrArg (fun z : (Wh).V ↦ evW z w) (hG.1.1 x y)).trans
        (Representations.restrictedHermitianDual_action_apply W γW hB Q.ambient_preservesBracket x (G y) w)
    have hGe (y : Y.V) (v : Z.V) : GFull y (j v) = fFull y v := by
      exact (Q.rationalHermitianCounit_evaluation hP hB Z (G y) v).symm.trans
        (congrArg (fun z : (Zh).V ↦ evZ z v) (LinearMap.congr_fun hG.2 y))
    have h := Q.fullOppositeHermitianLift_unique hP Z Y.action fFull hLie hGx hGe
    apply LinearMap.ext
    intro y
    apply Representations.restrictedHermitianEvaluation_injective W γW hB Q.ambient_preservesBracket
    apply LinearMap.ext
    intro w
    exact (LinearMap.congr_fun (LinearMap.congr_fun h y) w).trans (he y w).symm

theorem rationalHermitianDual_isCoinduced :
    Representations.IsCoinduced Q.q.incl (Q.inflateParabolic Zh) Wh :=
  ⟨e, Q.rationalHermitianCounit_intertwines hP hB Z, Q.rationalHermitianCounit_isUniversal hP Z hB⟩

/-- Hermitian duality identifies rational opposite induction with parabolic coinduction
of the rational Hermitian-dual Levi coefficient. -/
theorem rationalHermitianDual_nonempty_iso (M : Representations.{u} Q.ambientPair)
    (hM : Representations.IsCoinduced Q.q.incl (Q.inflateParabolic Zh) M) : Nonempty (Wh ≅ M) :=
  Representations.IsCoinduced.nonempty_iso (Q.rationalHermitianDual_isCoinduced hP Z hB) hM (Iso.refl _)

/-- The rational Hermitian dual of opposite induction is the rational parabolic coinduced module. -/
theorem rationalHermitianDual_oppositeInduced_nonempty_iso :
    Nonempty (Wh ≅ RationalCoinduction.coinduced.{u, u, u} (P := Q.ambientPair) Q.q
      (Q.inflateParabolic Zh) Q.ambient_preservesBracket) :=
  Q.rationalHermitianDual_nonempty_iso hP Z hB _
    (RationalCoinduction.isCoinduced.{u, u, u} (P := Q.ambientPair) Q.q
      (Q.inflateParabolic Zh) Q.ambient_preservesBracket)

end ClassicalFPP.ProperThetaStableParabolic
