import ClassicalFPP.CompactOppositeNilradicalChains
import ClassicalFPP.LieTraceDerivation
import ClassicalFPP.CompactLeviTangentDimension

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

local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "N" => Q.compactOppositeNilradical
local notation "iN" => LieSubalgebra.incl (Q.compactOppositeNilradical)
private abbrev nilradicalCoaction : TauCeti.Comodule ℂ B (N) :=
  Q.compactOppositeRadicalCoaction hC hB
local notation "cN" => Q.nilradicalCoaction hC hB

set_option backward.isDefEq.respectTransparency false in
private theorem nilradicalInclusion_colinear :
    ((iN).toLinearMap.rTensor B).comp (cN).coact = (O).adjoint.coact.comp (iN).toLinearMap := by
  letI := (O).adjoint
  exact (TauCeti.Subcomodule.subtype (Q.compactOppositeRadicalSubcomodule hC hB)).map_coact

private abbrev nilradicalAmbientIncl : (N) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀) :=
  P.k.incl.comp ((J).incl.comp (iN))

private abbrev nilradicalTangentAction (D : AlgebraicGroupLieAlgebra ℂ B) : Module.End ℂ (N) :=
  (LinearMap.tensorComponent (tangentFunctional B D)).comp (cN).coact

private theorem nilradicalInclusion_differential (D : AlgebraicGroupLieAlgebra ℂ B) (x : N) :
    (iN) (Q.nilradicalTangentAction hC hB D x) = ⁅(O).inclusion D, (iN) x⁆ := by
  letI := (O).adjoint
  letI := cN
  let j : Hom ℂ B (N) (J) := ⟨(iN).toLinearMap, Q.nilradicalInclusion_colinear hC hB⟩
  exact (differential_natural D j x).symm.trans
    (Q.compactOppositeParabolicPair_adjoint_differential hC hB D ((iN) x))

private theorem nilradicalAmbient_differential (D : AlgebraicGroupLieAlgebra ℂ B) (x : N) :
    Q.nilradicalAmbientIncl (Q.nilradicalTangentAction hC hB D x) =
      ⁅Q.ambientPair.inclusion D, Q.nilradicalAmbientIncl x⁆ := by
  let j := P.k.incl.comp (J).incl
  have hinc : j ((O).inclusion D) = Q.ambientPair.inclusion D :=
    DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D
  exact (congrArg j (Q.nilradicalInclusion_differential hC hB D x)).trans
    ((j.map_lie _ _).trans (congrArg (fun z ↦ ⁅z, j ((iN) x)⁆) hinc))

private theorem nilradicalTangentAction_derivation (D : AlgebraicGroupLieAlgebra ℂ B) (x y : N) :
    Q.nilradicalTangentAction hC hB D ⁅x, y⁆ =
      ⁅Q.nilradicalTangentAction hC hB D x, y⁆ + ⁅x, Q.nilradicalTangentAction hC hB D y⁆ := by
  apply Subtype.ext
  change (iN) (Q.nilradicalTangentAction hC hB D ⁅x, y⁆) =
    ⁅(iN) (Q.nilradicalTangentAction hC hB D x), (iN) y⁆ +
      ⁅(iN) x, (iN) (Q.nilradicalTangentAction hC hB D y)⁆
  rw [Q.nilradicalInclusion_differential, (iN).map_lie,
    Q.nilradicalInclusion_differential, Q.nilradicalInclusion_differential]
  exact leibniz_lie ((O).inclusion D) ((iN) x) ((iN) y)

include hC hB in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual compact opposite nilradical has trace-free adjoint operators. -/
theorem compactOppositeNilradical_trace_ad_eq_zero (x : N) :
    LinearMap.trace ℂ (N) (LieAlgebra.ad ℂ (N) x) = 0 := by
  obtain ⟨D, hD⟩ := Q.exists_compactLeviTangent_grading hC
  let T := Q.nilradicalTangentAction hC hB D
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have ht := Q.nilradicalAmbient_differential hC hB D v
    change Q.nilradicalTangentAction hC hB D v = 0 at hv
    rw [hD, hv, map_zero] at ht
    have hvL : Q.nilradicalAmbientIncl v ∈ Q.l :=
      Q.mem_levi_iff_grading_lie_eq_zero.mpr ht.symm
    have hz := Q.isCompl_parabolic_oppositeRadical.disjoint.le_bot
      (show Q.nilradicalAmbientIncl v ∈ Q.q.toSubmodule ⊓ Q.oppositeRadical.toSubmodule from
        ⟨Q.levi_le_parabolic hvL, v.property⟩)
    have hv0 : Q.nilradicalAmbientIncl v = 0 := by simpa only [Submodule.mem_bot] using hz
    exact Subtype.ext (Subtype.ext (Subtype.ext hv0))
  exact ClassicalFPP.trace_ad_eq_zero_of_surjective_derivation T
    (Q.nilradicalTangentAction_derivation hC hB D)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) rfl).mp hi) x

include hC hB in
/-- The compact opposite nilradical has the cohomological induction dimension. -/
theorem finrank_compactOppositeNilradical : Module.finrank ℂ (N) = Q.degree :=
  (Q.compactOppositeLeviQuotientRadicalEquiv hC hB).finrank_eq.symm.trans
    (Q.finrank_compactOppositeLeviQuotient hC hB)

/-- Homology of the actual compact nilradical complex vanishes above the induction degree. -/
theorem compactOppositeNilradicalHomology_isZero_above_degree
    (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB)) (n : ℕ) (hn : Q.degree < n) :
    CategoryTheory.Limits.IsZero ((Q.compactOppositeNilradicalChainComplex hC hB Y).homology n) :=
  (Q.compactOppositeRelativeHomology_isZero_above_degree hC hB Y n hn).of_iso
    (HomologicalComplex.homologyMapIso (Q.compactOppositeNilradicalChainIso hC hB Y) n)

set_option maxHeartbeats 610000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact opposite nilradical acts trivially on the normalized Levi coefficient. -/
theorem compactOppositeLeviCoefficient_action_nilradical
    (Z : Representations.{u} Q.leviPair) (x : N) :
    (Q.compactOppositeLeviCoefficient hC hB Z).action ((iN) x) = 0 := by
  let y := compactIntersectionIncl (P := P) Q.oppositeParabolic ((iN) x)
  let z : Q.oppositeRadical := ⟨Q.nilradicalAmbientIncl x, x.property⟩
  have hp : Q.oppositeLeviProjection y = 0 :=
    Q.oppositeLeviProjection_apply y 0 z (by
      change (y : ℂ ⊗[ℝ] g₀) = (0 : ℂ ⊗[ℝ] g₀) + (z : ℂ ⊗[ℝ] g₀)
      simp only [zero_add]
      rfl)
  exact (congrArg (fun u : Q.l ↦ (Q.normalizedLevi Z).action u) hp).trans
    (map_zero (Q.normalizedLevi Z).action)

private theorem tensorSum_of_zero {E F : Type u} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {a : Module.End ℂ E} (ha : a = 0) (v : E) (w y : F) :
    a v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] y = v ⊗ₜ[ℂ] y := by
  rw [ha, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add]

set_option maxHeartbeats 520000 in

/-- In the normalized tensor coefficient, the nilradical acts only on the second factor. -/
theorem compactOppositeLeviCoefficient_tensor_action_nilradical
    (Z : Representations.{u} Q.leviPair) (W : Representations.{u} (Q.compactOppositeParabolicPair hC hB))
    (x : N) (v : (Q.compactOppositeLeviCoefficient hC hB Z).V) (w : W.V) :
    (Representations.tensorProduct (Q.compactOppositeLeviCoefficient hC hB Z) W hB).action ((iN) x)
      (v ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] W.action ((iN) x) w := by
  exact (Representations.tensorProduct_action_tmul
    (Q.compactOppositeLeviCoefficient hC hB Z) W hB ((iN) x) v w).trans
    (tensorSum_of_zero (Q.compactOppositeLeviCoefficient_action_nilradical hC hB Z x)
      v w (W.action ((iN) x) w))

variable [DecidableEq ι] [DecidableEq κ]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "eM" => PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
local notation "eO" => PairHecke.enoughProjectives S hS hSfin (Q.compactOppositeParabolicPair_preservesBracket hC hB)
local notation "DB" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual bottom-layer multiplicities are computed by the compact opposite
nilradical complex with the normalized tensor coefficient. -/
def compactBottomLayer_compactHomIsoNilradicalHomology
    (Z : Representations.{u} Q.leviPair) (n : ℕ) :
    letI := eM; letI := eO
    ModuleCat.of ℂ (T ⟶ ((DB) n).obj (Q.oppositeInducedCompactSubmodule hC Z).asGK) ≅
      (Q.compactOppositeNilradicalChainComplex hC hB
        (Q.compactOppositeMultiplicityCoefficient hC hB T Z)).homology n := by
  letI := eM
  letI := eO
  exact Q.compactBottomLayer_compactHomIsoRelativeHomology hC hB
      D hD hDfin S hS hSfin i₀ h₀ T l hl h₁ Z n ≪≫
    HomologicalComplex.homologyMapIso
      (Q.compactOppositeNilradicalChainIso hC hB
        (Q.compactOppositeMultiplicityCoefficient hC hB T Z)).symm n

end ClassicalFPP.ProperThetaStableParabolic
