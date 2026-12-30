import ClassicalFPP.CompactGradingSpectrum
import ClassicalFPP.ExtremalCoinvariants
import ClassicalFPP.CompactOppositeCoinvariantDual
import ClassicalFPP.CompactLeviTangentDimension

noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "RT" => actionCoinvariantRelations
  (LinearMap.comp (LieHom.toLinearMap (Representations.action (OT)))
    (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical))))
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)

/-- The original quotient uses exactly the compact opposite-radical action relations. -/
theorem compactType_nilradicalRelations_eq :
    RT = actionCoinvariantRelations (T.action.toLinearMap.comp
      (Q.oppositeRadical.comap P.k.incl).incl.toLinearMap) := by
  apply le_antisymm
  · refine iSup_le fun X ↦ ?_
    exact le_iSup_of_le (⟨((X : Q.oppositeParabolic.comap P.k.incl) : P.k), X.property⟩ :
      Q.oppositeRadical.comap P.k.incl) le_rfl
  · refine iSup_le fun X ↦ ?_
    let Y : Q.compactOppositeNilradical := ⟨⟨X,
      (show Q.oppositeRadical.toSubmodule ≤ Q.oppositeParabolic.toSubmodule from le_sup_right)
        X.property⟩, X.property⟩
    exact le_iSup_of_le Y le_rfl

local instance : LieRingModule P.k T.V := LieRingModule.compLieHom T.V T.action
local instance : LieModule ℂ P.k T.V := LieModule.compLieHom T.V T.action

/-- The actual rational nilradical quotient is simple once the original compact
type is irreducible as a Lie module. All grading hypotheses are proved here. -/
theorem compactType_nilradicalCoinvariants_simple_of_lieIrreducible
    [LieModule.IsIrreducible ℂ P.k T.V] (hreal : P.AdjointDefinedOverReal)
    (H : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ v : T.V, v ≠ 0 → 0 < (H.toForm v v).re) :
    letI := cQT
    Nontrivial (QT) ∧ ∀ S : TauCeti.Subcomodule ℂ B (QT), S = ⊥ ∨ S = ⊤ := by
  letI := cQT
  letI : Nontrivial T.V := LieModule.nontrivial_of_isIrreducible ℂ P.k T.V
  obtain ⟨z, hne, hmax⟩ := Q.compactType_grading_maximalEigenspace hC T
  have hn : (Q.oppositeRadical.comap P.k.incl).toSubmodule ≤
      ⨆ w : {w : ℂ // w.re < 0}, Q.compactGradingAction.eigenspace (- -w.1) := by
    change Q.compactOppositeRadicalSubspace ≤ _
    rw [Q.compactOppositeRadicalSubspace_eq_gradingPart]
    refine iSup₂_le fun w hw ↦ le_iSup_of_le (⟨w, hw⟩ : {w : ℂ // w.re < 0}) ?_
    simp only [neg_neg]
    exact le_rfl
  have hb : (Q.q.comap P.k.incl).toSubmodule ≤ (Q.l.comap P.k.incl).toSubmodule ⊔
      ⨆ w : {w : ℂ // 0 < w.re}, Q.compactGradingAction.eigenspace w.1 := by
    apply Q.compactParabolic_le_levi_sup_positiveGrading.trans
    refine sup_le_sup le_rfl ?_
    refine iSup₂_le fun w hw ↦ ?_
    exact le_iSup (fun w : {w : ℂ // 0 < w.re} ↦ Q.compactGradingAction.eigenspace w.1) ⟨w, hw⟩
  have hcrit : Nontrivial (QT) ∧ ∀ U : Submodule ℂ (QT),
      (∀ X : P.k, X ∈ Q.l.comap P.k.incl → ∀ v : T.V,
        (RT).mkQ v ∈ U → (RT).mkQ (T.action X v) ∈ U) → U = ⊥ ∨ U = ⊤ := by
    let assertion (R : Submodule ℂ T.V) : Prop := Nontrivial (T.V ⧸ R) ∧
      ∀ U : Submodule ℂ (T.V ⧸ R),
        (∀ X : P.k, X ∈ Q.l.comap P.k.incl → ∀ v : T.V,
          R.mkQ v ∈ U → R.mkQ (T.action X v) ∈ U) → U = ⊥ ∨ U = ⊤
    change assertion RT
    refine (congrArg assertion (Q.compactType_nilradicalRelations_eq hC hB T)).mpr ?_
    exact actionCoinvariants_irreducible_of_maximalEigenspace
      (Q.oppositeRadical.comap P.k.incl) (Q.q.comap P.k.incl) (Q.l.comap P.k.incl)
      Q.compactParabolic_sup_opposite_eq_top Q.compactGradingElement
      (fun w : {w : ℂ // w.re < 0} ↦ -w.1) (fun w : {w : ℂ // 0 < w.re} ↦ w.1)
      (fun w ↦ by simpa only [Complex.neg_re] using neg_pos.mpr w.property)
      (fun w ↦ w.property) hn hb (Q.compactLevi_grading_lie_eq_zero) z
      (Q.compactType_grading_eigenspaces_eq_top hC hreal T H hp) hmax hne
  refine ⟨hcrit.1, fun S ↦ ?_⟩
  letI := (OT).coaction
  letI : TauCeti.Comodule ℂ B T.V := (OT).coaction
  let cN := Q.compactOppositeRadicalCoaction hC hB
  let iN := (Q.compactOppositeNilradical).incl
  let ρ := (OT).action.toLinearMap.comp iN.toLinearMap
  have hf : ∀ (a : B →ₐ[ℂ] ℂ) x v,
      atPoint a (OT).coaction (ρ x v) = ρ (atPoint a cN x) (atPoint a (OT).coaction v) := by
    intro a x v
    have hi : atPoint a (Q.compactOppositeParabolicPair hC hB).adjoint (iN x) =
        iN (atPoint a cN x) :=
      atPoint_natural a iN.toLinearMap (Q.compactOppositeNilradicalIncl_colinear hC hB) x
    change atPoint a (OT).coaction ((OT).action (iN x) v) =
      (OT).action (iN (atPoint a cN x)) (atPoint a (OT).coaction v)
    rw [← hi]
    exact (OT).atPoint_action a (iN x) v
  let p : Hom ℂ B (OT).V (QT) := actionCoinvariantProjection cN (OT).coaction ρ hB hf
  have hstable : ∀ X : P.k, X ∈ Q.l.comap P.k.incl → ∀ v : T.V,
      (RT).mkQ v ∈ S.toSubmodule → (RT).mkQ (T.action X v) ∈ S.toSubmodule := by
    intro X hX v hv
    have hx : X ∈ (Q.compactLeviTangent hC).toSubmodule := by
      rw [Q.compactLeviTangent_toSubmodule hC]
      exact hX
    obtain ⟨D, rfl⟩ := hx
    have hd := LinearMap.congr_fun ((OT).differential D) v
    have he := RationalComodule.differential_natural D p v
    have hs := RationalComodule.differential_natural D S.subtype (⟨(RT).mkQ v, hv⟩ : S)
    have hmem := (coactComponent (tangentFunctional B D) (⟨(RT).mkQ v, hv⟩ : S)).property
    change T.action _ v = coactComponent (tangentFunctional B D) v at hd
    change coactComponent (tangentFunctional B D) ((RT).mkQ v) =
      (RT).mkQ (coactComponent (tangentFunctional B D) v) at he
    have heq := (congrArg (fun w : T.V ↦ (RT).mkQ w) hd).trans (he.symm.trans hs)
    exact (congrArg (fun u : QT ↦ u ∈ S.toSubmodule) heq).mpr hmem
  rcases hcrit.2 S.toSubmodule hstable with hS | hS
  · left; exact TauCeti.Subcomodule.toSubmodule_eq_bot.mp hS
  · right; exact TauCeti.Subcomodule.toSubmodule_eq_top.mp hS

end ClassicalFPP.ProperThetaStableParabolic
