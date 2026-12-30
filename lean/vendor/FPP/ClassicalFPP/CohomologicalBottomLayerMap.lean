import ClassicalFPP.LieInductionSubmodule
import ClassicalFPP.BottomLayerMorphism

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B : Type u} [CommRing B] [Bialgebra ℂ B]

open Representations in
private theorem restrict_inflate_coaction
    {a b d : Type u} [LieRing a] [LieAlgebra ℂ a] [LieRing b] [LieAlgebra ℂ b]
    [LieRing d] [LieAlgebra ℂ d]
    {A : GKCoordinates B a} [A.Presentation]
    {C : GKCoordinates B b} [C.Presentation] {F : GKCoordinates B d} [F.Presentation]
    (j : a →ₗ⁅ℂ⁆ b) (hj : j.comp A.inclusion = C.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp A.adjoint.coact = C.adjoint.coact.comp j.toLinearMap)
    (p : b →ₗ⁅ℂ⁆ d) (hp : p.comp C.inclusion = F.inclusion)
    (hb : (p.toLinearMap.rTensor B).comp C.adjoint.coact = F.adjoint.coact.comp p.toLinearMap)
    (Y : Representations.{u} F) :
    ((restrictLieFunctor j hj ha).obj (inflate p hp hb Y)).coaction = Y.coaction :=
  (inflate_coaction j hj ha (inflate p hp hb Y)).trans (inflate_coaction p hp hb Y)

open Representations in
private theorem restrict_inflate_action
    {a b d : Type u} [LieRing a] [LieAlgebra ℂ a] [LieRing b] [LieAlgebra ℂ b]
    [LieRing d] [LieAlgebra ℂ d]
    {A : GKCoordinates B a} [A.Presentation]
    {C : GKCoordinates B b} [C.Presentation] {F : GKCoordinates B d} [F.Presentation]
    (j : a →ₗ⁅ℂ⁆ b) (hj : j.comp A.inclusion = C.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp A.adjoint.coact = C.adjoint.coact.comp j.toLinearMap)
    (p : b →ₗ⁅ℂ⁆ d) (hp : p.comp C.inclusion = F.inclusion)
    (hb : (p.toLinearMap.rTensor B).comp C.adjoint.coact = F.adjoint.coact.comp p.toLinearMap)
    (Y : Representations.{u} F) :
    ((restrictLieFunctor j hj ha).obj (inflate p hp hb Y)).action =
      (Y.action.comp p).comp j := by
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro v
  rfl

section

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [R : P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (Z : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "U" => UniversalEnvelopingAlgebra ℂ g

local notation "Ind" => pairModule H P Q Z hP hi hinc hder

/-- The comparison takes each induced generator to the specified vector. -/
def PreservesInducedGenerators (X : Representations.{u} P) (S : X.StableSubmodule)
    (F : U → Z.V → X.V) (e : (Ind) ≅ S.asGK) : Prop :=
  ∀ (a : U) (v : Z.V),
    S.inclusion (linearMap e.hom (a • compactLieInducedGenerator H Z.action v)) = F a v

private theorem generatedIso (X : Representations.{u} P) (S : X.StableSubmodule)
    (d : TauCeti.Comodule ℂ B Z.V) (hd : Z.coaction = d) (F : U → Z.V → X.V)
    (G : letI := EnvelopingCoaction.comodule P.adjoint hP
         letI := d
         letI := tensor ℂ B U Z.V
         letI := X.coaction
         {f : Hom ℂ B (U ⊗[ℂ] Z.V) X.V // ∀ a : U, ∀ v : Z.V, f (a ⊗ₜ[ℂ] v) = F a v})
    (α : H →ₗ⁅ℂ⁆ Module.End ℂ Z.V) (hα : Z.action = α)
    (h : ∃ E : compactLieInducedModule H α ≃ₗ[ℂ] S.asGK.V,
      (∀ (a : U) (v : Z.V), S.inclusion (E (a • compactLieInducedGenerator H α v)) =
        F a v) ∧
      ∀ (x : g) y, E (UniversalEnvelopingAlgebra.ι ℂ x • y) = S.asGK.action x (E y)) :
    ∃ e : (Ind) ≅ S.asGK,
      PreservesInducedGenerators H P Q Z hP hi hinc hder X S F e := by
  subst α
  obtain ⟨E, he, hact⟩ := h
  obtain ⟨e, h'⟩ := isoOfGenerators H P Q Z hP hi hinc hder X S d hd E hact G.val
    (fun a v ↦ (he a v).trans (G.property a v).symm)
  refine ⟨e, fun a v ↦ ?_⟩
  exact (congrArg S.inclusion (LinearMap.congr_fun h' _)).trans (he a v)

section

variable {b d : Type u} [LieRing b] [LieAlgebra ℂ b] [LieRing d] [LieAlgebra ℂ d]
  {C : GKCoordinates B b} [C.Presentation] {A : GKCoordinates B d} [A.Presentation]
  (j : H →ₗ⁅ℂ⁆ b) (hj : j.comp Q.inclusion = C.inclusion)
  (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact = C.adjoint.coact.comp j.toLinearMap)
  (p : b →ₗ⁅ℂ⁆ d) (hp : p.comp C.inclusion = A.inclusion)
  (hb : (p.toLinearMap.rTensor B).comp C.adjoint.coact = A.adjoint.coact.comp p.toLinearMap)
  (Y : Representations.{u} A)

local notation "VY" => CategoryTheory.Functor.obj (restrictLieFunctor j hj ha)
  (Representations.inflate p hp hb Y)
local notation "DY" => LieHom.comp (LieHom.comp Y.action p) j

set_option maxHeartbeats 450000 in
private theorem generatedInflationIso (X : Representations.{u} P) (S : X.StableSubmodule)
    (F : U → Y.V → X.V)
    (G : letI := EnvelopingCoaction.comodule P.adjoint hP
         letI := Y.coaction
         letI := tensor ℂ B U Y.V
         letI := X.coaction
         {f : Hom ℂ B (U ⊗[ℂ] Y.V) X.V // ∀ a : U, ∀ v : Y.V, f (a ⊗ₜ[ℂ] v) = F a v})
    (h : ∃ E : compactLieInducedModule H (DY) ≃ₗ[ℂ] S.asGK.V,
      (∀ (a : U) (v : Y.V), S.inclusion (E (a • compactLieInducedGenerator H (DY) v)) =
        F a v) ∧
      ∀ (x : g) y, E (UniversalEnvelopingAlgebra.ι ℂ x • y) = S.asGK.action x (E y)) :
    ∃ e : pairModule H P Q (VY) hP hi hinc hder ≅ S.asGK,
      PreservesInducedGenerators H P Q (VY) hP hi hinc hder X S F e :=
  generatedIso H P Q (VY) hP hi hinc hder X S Y.coaction
    (restrict_inflate_coaction (A := Q) (C := C) (F := A) j hj ha p hp hb Y)
    F G (DY) (restrict_inflate_action (A := Q) (C := C) (F := A) j hj ha p hp hb Y) h

end

end

end ClassicalFPP.RationalInduction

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

local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "D" => LieHom.comp (LieHom.comp (Representations.action (L)) Q.oppositeLeviProjection)
  (compactIntersectionIncl (P := P) Q.oppositeParabolic)

variable (hB : AlgebraicPointsSeparate B)

local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "iO" => compactIntersectionIncl (P := P) Q.oppositeParabolic
local notation "aJ" => Q.compactOppositeParabolicPair_adjoint hC hB
local notation "tJ" => Q.compactOppositeParabolicPair_inclusion hC hB
local notation "bM" => Q.compactLieAtLeviGroup_preservesBracket hC

set_option maxHeartbeats 320000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact opposite induction identifies with the submodule that
defines the bottom-layer map, compatibly with both algebraic actions. -/
theorem exists_compactOppositeInducedPair_iso :
    let S := Q.oppositeInducedCompactSubmodule hC Z
    ∃ E : Q.compactOppositeInducedPair hC Z hB ≅ S.asGK,
      RationalInduction.PreservesInducedGenerators J (M) (O)
        (Q.compactOppositeCoefficient hC Z hB) (bM) (aJ) (tJ)
        (Q.compactLieAtLeviGroup_adjoint_differential hC) (X) S
        (fun a v ↦ Umap P.k.incl a • jL v) E := by
  intro S
  exact RationalInduction.generatedInflationIso J (M) (O) (bM) (aJ) (tJ)
    (Q.compactLieAtLeviGroup_adjoint_differential hC)
    (C := Q.oppositePair) (A := Q.leviPair)
    iO (Q.compactOppositeParabolicPair_intoOpposite_inclusion hC hB)
    (Q.compactOppositeParabolicPair_intoOpposite_adjoint hC hB)
    Q.oppositeLeviProjection Q.opposite_projection_inclusion Q.oppositeLeviProjection_rational
    (L) (X) S (fun a v ↦ Umap P.k.incl a • jL v) (Q.compactEnvelopingActionHom hC Z)
    (Q.exists_oppositeInducedCompactSubmodule_inductionEquiv hC Z)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The opposite invariant form on compact enveloping translates of
inducing vectors is computed by the parabolic enveloping projection. -/
theorem exists_oppositeHermitianForm_compactEnvelopingEvaluation
    (hP : P.AdjointDefinedOverReal) (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) :
    ∃ H : (I).InvariantHermitianForm (Q.ambientPairConjugation hP),
      ∀ (a c : U P.k) (v w : Z.V),
        H.toForm (Umap P.k.incl a • j v) (Umap P.k.incl c • j w) =
          b.toForm v (UniversalEnvelopingAlgebra.lift ℂ (L).action
            (Q.envelopingProjection
              (complexEnvelopingAdjoint g₀ (Umap P.k.incl a) * Umap P.k.incl c)) w) := by
  obtain ⟨H, hcoeff, hAdj⟩ := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z hP b
  refine ⟨H, fun a c v w ↦ ?_⟩
  let u := complexEnvelopingAdjoint g₀ (Umap P.k.incl a) * Umap P.k.incl c
  have he : Q.comparisonCounit (L) (u • j w) =
      UniversalEnvelopingAlgebra.lift ℂ (L).action (Q.envelopingProjection u) w := by
    let N := compactLieInductionRelations Q.oppositeParabolic (Q.normalizedOppositeAction Z)
    have hN : N.mkQ (u ⊗ₜ[ℂ] w) = u • j w := by
      change N.mkQ (u ⊗ₜ[ℂ] w) = u • N.mkQ (1 ⊗ₜ[ℂ] w)
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hN]
    exact (Q.comparisonCounit_mk (L) (u ⊗ₜ[ℂ] w)).trans (Q.envelopingCoefficient_tmul (L) u w)
  calc
    _ = H.toForm (j v) (u • j w) := by
      rw [hAdj, mul_smul]
    _ = _ := (hcoeff v (u • j w)).trans (congrArg (b.toForm v) he)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- On compact enveloping translates, the invariant form can be computed
entirely with the compact parabolic enveloping projection. -/
theorem exists_oppositeHermitianForm_compactProjectionEvaluation
    (hP : P.AdjointDefinedOverReal) (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) :
    ∃ H : (I).InvariantHermitianForm (Q.ambientPairConjugation hP),
      ∀ (a c a' : U P.k) (v w : Z.V),
        Umap P.k.incl a' = complexEnvelopingAdjoint g₀ (Umap P.k.incl a) →
        H.toForm (Umap P.k.incl a • j v) (Umap P.k.incl c • j w) =
          b.toForm v (UniversalEnvelopingAlgebra.lift ℂ (L).action
            (Umap (compactIntersectionIncl (P := P) Q.l) (Q.compactEnvelopingProjection (a' * c))) w) := by
  obtain ⟨H, hH⟩ := Q.exists_oppositeHermitianForm_compactEnvelopingEvaluation Z hP b
  refine ⟨H, fun a c a' v w ha ↦ ?_⟩
  have he := LinearMap.congr_fun Q.envelopingProjection_compact (a' * c)
  change Q.envelopingProjection (Umap P.k.incl (a' * c)) =
    Umap (compactIntersectionIncl (P := P) Q.l) (Q.compactEnvelopingProjection (a' * c)) at he
  rw [map_mul, ha] at he
  exact (hH a c v w).trans (congrArg
    (fun x ↦ b.toForm v (UniversalEnvelopingAlgebra.lift ℂ (L).action x w)) he)

end ClassicalFPP.ProperThetaStableParabolic
