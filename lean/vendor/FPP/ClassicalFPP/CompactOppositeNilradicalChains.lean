import ClassicalFPP.CompactOppositeNilradicalCoaction
import ClassicalFPP.CompactAbsoluteChainComplex
import ClassicalFPP.CompactPairExterior
import ClassicalFPP.CoinvariantQuotient

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

/-- The compact opposite nilradical as a Lie subalgebra of its compact parabolic. -/
abbrev compactOppositeNilradical : LieSubalgebra ℂ (Q.oppositeParabolic.comap P.k.incl) :=
  Q.oppositeRadical.comap (P.k.incl.comp (Q.oppositeParabolic.comap P.k.incl).incl)

local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "H" => Q.compactOppositeLeviTangent hC hB
local notation "HPair" => Q.compactOppositeLeviTangentPair hC hB
local notation "N" => Q.compactOppositeNilradical
local notation "iN" => LieSubalgebra.incl (Q.compactOppositeNilradical)
private abbrev nilradicalCoaction : TauCeti.Comodule ℂ B (N) :=
  Q.compactOppositeRadicalCoaction hC hB
local notation "cN" => Q.nilradicalCoaction hC hB
local notation "cQ" => quotientAdjointComodule (H) (O) (HPair)
  (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB
private abbrev nilradicalQuotientEquiv : ((J) ⧸ (H).toSubmodule) ≃ₗ[ℂ] (N) :=
  Q.compactOppositeLeviQuotientRadicalEquiv hC hB
local notation "eQ" => Q.nilradicalQuotientEquiv hC hB
local notation "bN" => LieHom.toLinearMap (LieAlgebra.ad ℂ (Q.compactOppositeNilradical))
local notation "bJ" => LieHom.toLinearMap (LieAlgebra.ad ℂ (Q.oppositeParabolic.comap P.k.incl))

set_option backward.isDefEq.respectTransparency false in
private theorem nilradicalInclusion_colinear :
    ((iN).toLinearMap.rTensor B).comp (cN).coact = (O).adjoint.coact.comp (iN).toLinearMap := by
  letI := (O).adjoint
  exact (TauCeti.Subcomodule.subtype (Q.compactOppositeRadicalSubcomodule hC hB)).map_coact

private theorem nilradicalInclusion_atPoint (p : B →ₐ[ℂ] ℂ) (x : N) :
    atPoint p (O).adjoint ((iN) x) = (iN) (atPoint p (cN) x) :=
  atPoint_natural p (iN).toLinearMap (Q.nilradicalInclusion_colinear hC hB) x

private theorem nilradicalBracket_atPoint (p : B →ₐ[ℂ] ℂ) (x y : N) :
    atPoint p (cN) ((bN) x y) = (bN) (atPoint p (cN) x) (atPoint p (cN) y) := by
  apply Subtype.ext
  change (iN) (atPoint p (cN) ⁅x, y⁆) = ⁅(iN) (atPoint p (cN) x), (iN) (atPoint p (cN) y)⁆
  rw [← Q.nilradicalInclusion_atPoint hC hB p ⁅x, y⁆, (iN).map_lie x y]
  have he := (atPointLieEquiv p (O).adjoint
    (Q.compactOppositeParabolicPair_preservesBracket hC hB)).map_lie ((iN) x) ((iN) y)
  simpa only [atPointLieEquiv_apply, Q.nilradicalInclusion_atPoint hC hB] using he

variable (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB))

local notation "ρN" => Y.action.toLinearMap.comp (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical)))

private theorem nilradicalCoefficient_atPoint (p : B →ₐ[ℂ] ℂ) (x : N) (v : Y.V) :
    atPoint p Y.coaction ((ρN) x v) = (ρN) (atPoint p (cN) x) (atPoint p Y.coaction v) := by
  change atPoint p Y.coaction (Y.action ((iN) x) v) =
    Y.action ((iN) (atPoint p (cN) x)) (atPoint p Y.coaction v)
  rw [← Q.nilradicalInclusion_atPoint hC hB p x]
  exact Y.atPoint_action p ((iN) x) v

private theorem nilradicalCoefficient_lie (x y : N) (v : Y.V) :
    (ρN) x ((ρN) y v) = (ρN) ((bN) x y) v + (ρN) y ((ρN) x v) := by
  change Y.action ((iN) x) (Y.action ((iN) y) v) =
    Y.action ⁅(iN) x, (iN) y⁆ v + Y.action ((iN) y) (Y.action ((iN) x) v)
  have h := DFunLike.congr_fun (Y.action.map_lie ((iN) x) ((iN) y)) v
  exact sub_eq_iff_eq_add.mp (by
    simpa only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply] using h.symm)

/-- The rational compact coinvariants of the ordinary nilradical complex
with the actual restricted coefficient. -/
def compactOppositeNilradicalChainComplex : ChainComplex (ModuleCat ℂ) ℕ :=
  compactAbsoluteChainComplex (cN) Y.coaction (ρN) (bN) hB
    (Q.nilradicalBracket_atPoint hC hB) (Q.nilradicalCoefficient_atPoint hC hB Y)
    (fun x y ↦ (lie_skew y x).symm) (Q.nilradicalCoefficient_lie hC hB Y) leibniz_lie

local notation "Crel" => compactPairRelativeChainComplex (H) (O) (HPair)
  (Q.compactOppositeParabolicPair_preservesBracket hC hB)
  (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB Y
local notation "A" => Q.compactOppositeNilradicalChainComplex hC hB Y
local notation "π" => compactPairRelativeChainProjection (H) (O) (HPair)
  (Q.compactOppositeParabolicPair_preservesBracket hC hB)
  (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB Y
local notation "E" => compactPairExteriorEquiv (H) (O) (HPair)
  (Q.compactOppositeParabolicPair_preservesBracket hC hB)
  (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB
  (Q.compactOppositeLeviTangentPair_inclusion hC hB)
  (Q.compactOppositeParabolicPair_adjoint_differential hC hB) Y
  (Q.compactOppositeLeviTangentPair_full hC hB)

attribute [local irreducible] compactPairExteriorEquiv

local instance compactNilradicalExteriorChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains (N) Y.V n) := TensorProduct.addCommGroup
local instance compactNilradicalQuotientChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains ((J) ⧸ (H).toSubmodule) Y.V n) := TensorProduct.addCommGroup

private def exteriorQuotientEquiv (n : ℕ) :
    Chains (N) Y.V n ≃ₗ[ℂ] Chains ((J) ⧸ (H).toSubmodule) Y.V n :=
  LinearEquiv.ofLinearMap (exteriorChainMap (eQ).symm.toLinearMap LinearMap.id n)
    (exteriorChainMap (eQ).toLinearMap LinearMap.id n)
    (by apply chainMap_ext; intro v u
        change exteriorChainMap (eQ).symm.toLinearMap LinearMap.id n
          (exteriorChainMap (eQ).toLinearMap LinearMap.id n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u)) = _
        simp only [exteriorChainMap_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply])
    (by apply chainMap_ext; intro v u
        change exteriorChainMap (eQ).toLinearMap LinearMap.id n
          (exteriorChainMap (eQ).symm.toLinearMap LinearMap.id n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u)) = _
        simp only [exteriorChainMap_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply])

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private def exteriorQuotientHom (n : ℕ) :
    letI := rationalChainComodule (cN) Y.coaction n
    letI := rationalChainComodule (cQ) Y.coaction n
    Hom ℂ B (Chains (N) Y.V n) (Chains ((J) ⧸ (H).toSubmodule) Y.V n) := by
  letI := rationalChainComodule (cN) Y.coaction n
  letI := rationalChainComodule (cQ) Y.coaction n
  refine ⟨(Q.exteriorQuotientEquiv hC hB Y n).toLinearMap,
    colinear_of_algebraicPoints hB (c := rationalChainComodule (cN) Y.coaction n)
      (d := rationalChainComodule (cQ) Y.coaction n) _ ?_⟩
  intro p v
  have he : (Q.exteriorQuotientEquiv hC hB Y n).toLinearMap.comp
      (atPoint p (rationalChainComodule (cN) Y.coaction n)) =
      (atPoint p (rationalChainComodule (cQ) Y.coaction n)).comp
        (Q.exteriorQuotientEquiv hC hB Y n).toLinearMap := by
    apply chainMap_ext
    intro w u
    change exteriorChainMap (eQ).symm.toLinearMap LinearMap.id n
      (atPoint p (rationalChainComodule (cN) Y.coaction n) (exteriorPower.ιMulti ℂ n w ⊗ₜ[ℂ] u)) =
      atPoint p (rationalChainComodule (cQ) Y.coaction n)
        (exteriorChainMap (eQ).symm.toLinearMap LinearMap.id n (exteriorPower.ιMulti ℂ n w ⊗ₜ[ℂ] u))
    simp only [atPoint_rationalChainComodule, exteriorChainMap_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, nilradicalQuotientEquiv, nilradicalCoaction]
    apply congrArg (fun f : Fin n → ((J) ⧸ (H).toSubmodule) ↦
      exteriorPower.ιMulti ℂ n f ⊗ₜ[ℂ] atPoint p Y.coaction u)
    funext k
    exact Q.compactOppositeLeviQuotientRadicalEquiv_symm_atPoint hC hB p (w k)
  exact LinearMap.congr_fun he v

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private def nilradicalCoinvariantEquiv (n : ℕ) :
    letI := rationalChainComodule (cN) Y.coaction n
    letI := rationalChainComodule (cQ) Y.coaction n
    CompactAbsoluteChains (cN) Y.coaction n ≃ₗ[ℂ]
      CompactHecke.RationalCoinvariants (C := B) (V := Chains ((J) ⧸ (H).toSubmodule) Y.V n) := by
  letI := rationalChainComodule (cN) Y.coaction n
  letI := rationalChainComodule (cQ) Y.coaction n
  let e := Q.exteriorQuotientEquiv hC hB Y n
  let f := Q.exteriorQuotientHom hC hB Y n
  exact CompactHecke.coinvariantEquivOfSurjective f e.surjective
    (by change LinearMap.ker e.toLinearMap ≤ _
        rw [LinearMap.ker_eq_bot.mpr e.injective]
        exact bot_le)

private def nilradicalTermEquiv (n : ℕ) : (A).X n ≃ₗ[ℂ] (Crel).X n :=
  (Q.nilradicalCoinvariantEquiv hC hB Y n).trans (E n).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem nilradicalTermEquiv_projection (n : ℕ) (v : Chains (N) Y.V n) :
    Q.nilradicalTermEquiv hC hB Y n (compactAbsoluteChainProjection (cN) Y.coaction n v) =
      π n (exteriorChainMap (iN).toLinearMap LinearMap.id n v) := by
  letI := rationalChainComodule (cN) Y.coaction n
  letI := rationalChainComodule (cQ) Y.coaction n
  let q := (CompactHecke.coinvariantRelations B (Chains ((J) ⧸ (H).toSubmodule) Y.V n)).mkQ
  have hCE : Q.nilradicalCoinvariantEquiv hC hB Y n
      (compactAbsoluteChainProjection (cN) Y.coaction n v) =
      q (Q.exteriorQuotientEquiv hC hB Y n v) := rfl
  have he : (Q.exteriorQuotientEquiv hC hB Y n).toLinearMap =
      (quotientChainMap (H).toSubmodule n).comp
        (exteriorChainMap (iN).toLinearMap (LinearMap.id : Y.V →ₗ[ℂ] Y.V) n) := by
    apply chainMap_ext
    intro w u
    change exteriorChainMap (eQ).symm.toLinearMap LinearMap.id n
      (exteriorPower.ιMulti ℂ n w ⊗ₜ[ℂ] u) = _
    simp only [LinearMap.comp_apply, exteriorChainMap_apply, quotientChainMap_apply, LinearMap.id_apply]
    rfl
  have hrel : (E n) (π n (exteriorChainMap (iN).toLinearMap LinearMap.id n v)) =
      q (quotientChainMap (H).toSubmodule n (exteriorChainMap (iN).toLinearMap LinearMap.id n v)) :=
    compactPairExteriorEquiv_projection (H) (O) (HPair)
      (Q.compactOppositeParabolicPair_preservesBracket hC hB)
      (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB
      (Q.compactOppositeLeviTangentPair_inclusion hC hB)
      (Q.compactOppositeParabolicPair_adjoint_differential hC hB) Y
      (Q.compactOppositeLeviTangentPair_full hC hB) n
      (exteriorChainMap (iN).toLinearMap LinearMap.id n v)
  apply (E n).injective
  change (E n) ((E n).symm (Q.nilradicalCoinvariantEquiv hC hB Y n
    (compactAbsoluteChainProjection (cN) Y.coaction n v))) = _
  exact ((E n).apply_symm_apply _).trans (hCE.trans ((congrArg q (LinearMap.congr_fun he v)).trans hrel.symm))

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual compact relative complex equals rational compact coinvariants
of the ordinary compact opposite nilradical complex, with its restricted coefficient. -/
def compactOppositeNilradicalChainIso : (A) ≅ (Crel) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Q.nilradicalTermEquiv hC hB Y n).toModuleIso) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  letI := rationalChainComodule (cN) Y.coaction (j + 1)
  obtain ⟨v, rfl⟩ := (CompactHecke.coinvariantRelations B (Chains (N) Y.V (j + 1))).mkQ_surjective z
  symm
  change Q.nilradicalTermEquiv hC hB Y j
    (((A).d (j + 1) j).hom (compactAbsoluteChainProjection (cN) Y.coaction (j + 1) v)) =
    ((Crel).d (j + 1) j).hom
      (Q.nilradicalTermEquiv hC hB Y (j + 1) (compactAbsoluteChainProjection (cN) Y.coaction (j + 1) v))
  let dA := compactAbsoluteBoundary (cN) Y.coaction (ρN) (bN) hB
    (Q.nilradicalBracket_atPoint hC hB) (Q.nilradicalCoefficient_atPoint hC hB Y)
    (fun x y ↦ (lie_skew y x).symm) j
  have hdA : ((A).d (j + 1) j).hom = dA := by
    simp only [compactOppositeNilradicalChainComplex, compactAbsoluteChainComplex, ChainComplex.of_d]
    rfl
  have hAbs : dA (compactAbsoluteChainProjection (cN) Y.coaction (j + 1) v) =
      compactAbsoluteChainProjection (cN) Y.coaction j (boundary (ρN) (bN) j v) :=
    compactAbsoluteBoundary_projection (cN) Y.coaction (ρN) (bN) hB
      (Q.nilradicalBracket_atPoint hC hB) (Q.nilradicalCoefficient_atPoint hC hB Y)
      (fun x y ↦ (lie_skew y x).symm) j v
  have hNat := exteriorChainMap_boundary (ρN) (bN) Y.action.toLinearMap (bJ)
    (iN).toLinearMap (LinearMap.id : Y.V →ₗ[ℂ] Y.V)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm) j
  have hRel := compactPairRelativeChainProjection_boundary (H) (O) (HPair)
    (Q.compactOppositeParabolicPair_preservesBracket hC hB)
    (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB Y j
    (exteriorChainMap (iN).toLinearMap LinearMap.id (j + 1) v)
  calc
    _ = Q.nilradicalTermEquiv hC hB Y j
        (dA (compactAbsoluteChainProjection (cN) Y.coaction (j + 1) v)) :=
      congrArg (Q.nilradicalTermEquiv hC hB Y j)
        (LinearMap.congr_fun hdA (compactAbsoluteChainProjection (cN) Y.coaction (j + 1) v))
    _ = Q.nilradicalTermEquiv hC hB Y j
        (compactAbsoluteChainProjection (cN) Y.coaction j (boundary (ρN) (bN) j v)) :=
      congrArg (Q.nilradicalTermEquiv hC hB Y j) hAbs
    _ = π j (exteriorChainMap (iN).toLinearMap LinearMap.id j (boundary (ρN) (bN) j v)) :=
      Q.nilradicalTermEquiv_projection hC hB Y j _
    _ = π j (boundary Y.action.toLinearMap (bJ) j
        (exteriorChainMap (iN).toLinearMap LinearMap.id (j + 1) v)) :=
      congrArg (π j) (LinearMap.congr_fun hNat v)
    _ = ((Crel).d (j + 1) j).hom (π (j + 1) (exteriorChainMap (iN).toLinearMap LinearMap.id (j + 1) v)) :=
      hRel.symm
    _ = _ := congrArg ((Crel).d (j + 1) j).hom (Q.nilradicalTermEquiv_projection hC hB Y (j + 1) v).symm

set_option backward.isDefEq.respectTransparency false in
/-- The established nilradical comparison retains the actual exterior
inclusion on every absolute chain representative. -/
theorem compactOppositeNilradicalChainIso_projection (n : ℕ) (v : Chains (N) Y.V n) :
    (Q.compactOppositeNilradicalChainIso hC hB Y).hom.f n
        (compactAbsoluteChainProjection (cN) Y.coaction n v) =
      π n (exteriorChainMap (iN).toLinearMap LinearMap.id n v) :=
  Q.nilradicalTermEquiv_projection hC hB Y n v

end ClassicalFPP.ProperThetaStableParabolic
