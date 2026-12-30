import ClassicalFPP.LieInductionGenerator
import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.NormalizedOppositeHermitianFactorization
import ClassicalFPP.ParabolicCompactDegree
import ClassicalFPP.OppositeInducedGrading
import ClassicalFPP.RelativePBWInductionEmbedding
import ClassicalFPP.CompactOppositeParabolicPair
import ClassicalFPP.CompactLeviTangentPair

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair (L)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (Q.normalizedOppositeAction Z)
local notation "jL" => compactLieInducedGenerator Q.oppositeParabolic
  (LieHom.comp (Representations.action (L)) Q.oppositeLeviProjection)
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "Γ" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap
local notation "X" => CategoryTheory.Functor.obj (ResM) (I)
local notation "cU" => EnvelopingCoaction.comodule (GKCoordinates.adjoint (M))
  (Q.compactLieAtLeviGroup_preservesBracket hC)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
def compactEnvelopingActionHom :
    letI := cU; letI := (L).coaction; letI := tensor ℂ B (U P.k) (L).V; letI := (X).coaction
    {f : Hom ℂ B (U P.k ⊗[ℂ] (L).V) (X).V //
      ∀ a : U P.k, ∀ z : (L).V, f (a ⊗ₜ[ℂ] z) = Umap P.k.incl a • jL z} :=
  RationalInduction.restrictedGeneratorMap Q.oppositeParabolic Q.ambientPair Q.oppositePair
    (Q.inflateOpposite (L)) Q.ambient_preservesBracket Q.oppositePair_adjoint
    Q.opposite_inclusion Q.ambient_adjoint_differential (M)
    (Q.compactLieAtLeviGroup_preservesBracket hC) P.k.incl
    (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
    (L).coaction (inflate_coaction Q.oppositeLeviProjection Q.opposite_projection_inclusion
      Q.oppositeLeviProjection_rational (L))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact enveloping algebra applied to the inducing vectors defines
a rational Lie-stable subspace of the restricted opposite induction. -/
def oppositeInducedCompactSubmodule : (X).StableSubmodule := by
  let _ := (L).coaction
  let _ := cU
  let _ := tensor ℂ B (U P.k) (L).V
  let _ := (X).coaction
  let F := Q.compactEnvelopingActionHom hC Z
  let f := F.val
  refine ⟨f.range, ?_⟩
  intro x w hw
  obtain ⟨v, rfl⟩ := Hom.mem_range.mp hw
  clear hw
  let m := TensorProduct.map ((LinearMap.mul ℂ (U P.k)) (ι x)) (LinearMap.id : (L).V →ₗ[ℂ] (L).V)
  refine Hom.mem_range.mpr ⟨m v, ?_⟩
  have he : f.toLinearMap.comp m = ((X).action x).comp f.toLinearMap := by
    apply TensorProduct.ext'
    intro a z
    change f ((ι x * a) ⊗ₜ[ℂ] z) = (X).action x (f (a ⊗ₜ[ℂ] z))
    calc
      _ = Umap P.k.incl (ι x * a) • jL z := F.property _ _
      _ = (X).action x (Umap P.k.incl a • jL z) := by
        change Umap P.k.incl (ι x * a) • jL z = ι (x : 𝔤) • (Umap P.k.incl a • jL z)
        rw [map_mul, TauCeti.UniversalEnvelopingAlgebra.map_ι, mul_smul]
        rfl
      _ = _ := congrArg ((X).action x) (F.property a z).symm
  exact LinearMap.congr_fun he v

/-- Each inducing generator belongs to the compact submodule defining the
bottom layer. -/
theorem normalizedOppositeGenerator_mem_compactSubmodule (z : (L).V) :
    letI := (X).coaction
    (show (X).V from jL z) ∈ (Q.oppositeInducedCompactSubmodule hC Z).carrier := by
  let _ := (L).coaction
  let _ := cU
  let _ := tensor ℂ B (U P.k) (L).V
  let _ := (X).coaction
  let F := Q.compactEnvelopingActionHom hC Z
  have hz : F.val ((1 : U P.k) ⊗ₜ[ℂ] z) = (show (X).V from jL z) := by
    simpa only [map_one, one_smul] using F.property 1 z
  exact Hom.mem_range.mpr ⟨_, hz⟩

omit [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] in
/-- The compact positive nilradical complements the compact opposite parabolic. -/
theorem isCompl_compactRadical_oppositeParabolic :
    IsCompl Q.compactRadicalSubspace (Q.oppositeParabolic.comap P.k.incl).toSubmodule := by
  let H := (Q.oppositeParabolic.comap P.k.incl).toSubmodule
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · refine le_antisymm ?_ bot_le
    intro x hx
    have hx' : (x : 𝔤) ∈ Q.u.toSubmodule ⊓ Q.oppositeParabolic.toSubmodule := hx
    rw [Q.isCompl_radical_oppositeParabolic.disjoint.eq_bot] at hx'
    have hz : (x : 𝔤) = 0 := by simpa only [Submodule.mem_bot] using hx'
    simpa only [Submodule.mem_bot] using (Subtype.ext hz : x = (0 : P.k))
  · have hL : Q.compactLeviSubspace ≤ H := fun _ hx ↦
      (show Q.l.toSubmodule ≤ Q.oppositeParabolic.toSubmodule from le_sup_left) hx
    have hO : Q.compactOppositeRadicalSubspace ≤ H := fun _ hx ↦
      (show Q.oppositeRadical.toSubmodule ≤ Q.oppositeParabolic.toSubmodule from le_sup_right) hx
    have h := Q.compactLeviRadicalDecomposition.2.sup_eq_top
    apply top_unique
    rw [← h, sup_left_comm]
    exact sup_le_sup le_rfl (sup_le hL hO)

local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "D" => LieHom.comp (LieHom.comp (Representations.action (L)) Q.oppositeLeviProjection)
  (compactIntersectionIncl (P := P) Q.oppositeParabolic)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact submodule is the enveloping-algebra induction from the compact
opposite parabolic with the restricted normalized Levi coefficient. -/
theorem exists_oppositeInducedCompactSubmodule_inductionEquiv :
    let S := Q.oppositeInducedCompactSubmodule hC Z
    ∃ E : compactLieInducedModule J D ≃ₗ[ℂ] S.asGK.V,
      (∀ (a : U P.k) (v : (L).V), S.inclusion (E (a • compactLieInducedGenerator J D v)) =
        Umap P.k.incl a • jL v) ∧
      (∀ (x : P.k) (y : compactLieInducedModule J D),
        E (ι x • y) = S.asGK.action x (E y)) := by
  intro S
  let H := Q.oppositeParabolic
  let i := compactIntersectionIncl (P := P) H
  let f : Q.compactRadicalSubspace →ₗ[ℂ] Q.u.toSubmodule :=
    P.k.incl.toLinearMap.restrict (p := Q.compactRadicalSubspace) (q := Q.u.toSubmodule)
      (fun _ hx ↦ hx)
  have hf : Function.Injective f := by
    intro x y h
    have he : (f x : 𝔤) = (f y : 𝔤) := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  obtain ⟨F, hF, hgen, henv⟩ := exists_relativePBWInductionEmbedding H J P.k.incl i
    (LieHom.ext fun _ ↦ rfl) (LieHom.comp (Representations.action (L)) Q.oppositeLeviProjection)
    Q.u.toSubmodule Q.compactRadicalSubspace Q.isCompl_radical_oppositeParabolic
    Q.isCompl_compactRadical_oppositeParabolic f hf (fun _ ↦ rfl)
  let N := compactLieInductionRelations J D
  let q : U P.k ⊗[ℂ] (L).V →ₗ[ℂ] compactLieInducedModule J D := N.mkQ.restrictScalars ℂ
  let _ := (L).coaction
  let _ := cU
  let _ := tensor ℂ B (U P.k) (L).V
  let _ := (X).coaction
  let G := Q.compactEnvelopingActionHom hC Z
  have hq : F.comp q = G.val.toLinearMap := by
    apply TensorProduct.ext'
    intro a v
    change F (q (a ⊗ₜ[ℂ] v)) = G.val (a ⊗ₜ[ℂ] v)
    have h : q (a ⊗ₜ[ℂ] v) = a • compactLieInducedGenerator J D v := by
      change N.mkQ (a ⊗ₜ[ℂ] v) = a • N.mkQ (1 ⊗ₜ[ℂ] v)
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, hgen]
    exact (G.property a v).symm
  have hqsurj : Function.Surjective q := N.mkQ_surjective
  have hmem (x : compactLieInducedModule J D) : F x ∈ S.carrier := by
    obtain ⟨t, rfl⟩ := hqsurj x
    exact (Hom.mem_range (f := G.val)).mpr ⟨t, (LinearMap.congr_fun hq t).symm⟩
  let F' : compactLieInducedModule J D →ₗ[ℂ] S.asGK.V :=
    F.codRestrict S.carrier.toSubmodule hmem
  have hinj : Function.Injective F' := fun _ _ h ↦ hF (congrArg Subtype.val h)
  have hsurj : Function.Surjective F' := by
    intro z
    obtain ⟨t, ht⟩ := (Hom.mem_range (f := G.val)).mp z.property
    exact ⟨q t, Subtype.ext ((LinearMap.congr_fun hq t).trans ht)⟩
  refine ⟨LinearEquiv.ofBijective F' ⟨hinj, hsurj⟩, hgen, ?_⟩
  intro x y
  apply Subtype.ext
  change F (ι x • y) = ι (x : 𝔤) • F y
  rw [henv, TauCeti.UniversalEnvelopingAlgebra.map_ι]
  rfl

variable (hB : AlgebraicPointsSeparate B)

local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "iO" => compactIntersectionIncl (P := P) Q.oppositeParabolic
local notation "aJ" => Q.compactOppositeParabolicPair_adjoint hC hB
local notation "tJ" => Q.compactOppositeParabolicPair_inclusion hC hB
local notation "bM" => Q.compactLieAtLeviGroup_preservesBracket hC

abbrev compactOppositeCoefficient : Representations.{u} (O) :=
  (restrictLieFunctor iO (Q.compactOppositeParabolicPair_intoOpposite_inclusion hC hB)
    (Q.compactOppositeParabolicPair_intoOpposite_adjoint hC hB)).obj (Q.inflateOpposite (L))

/-- Enveloping-algebra induction from the compact opposite parabolic, with
the determinant-twisted inducing coefficient and the compact Levi coaction. -/
def compactOppositeInducedPair : Representations.{u} (M) :=
  RationalInduction.pairModule J (M) (O) (Q.compactOppositeCoefficient hC Z hB) (bM) (aJ) (tJ)
    (Q.compactLieAtLeviGroup_adjoint_differential hC)

end ClassicalFPP.ProperThetaStableParabolic
