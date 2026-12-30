import ClassicalFPP.SectionFourOriginalCompactRealConjugation
import ClassicalFPP.CompactLieHermitianConjugation

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 30000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem tangent_conjugation_natural {C D : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    (f : C →ₐc[ℂ] D) (γC : CoordinateConjugation C) (γD : CoordinateConjugation D)
    (hf : ∀ x, f (γC.equiv x) = γD.equiv (f x))
    (Z : AlgebraicGroupLieAlgebra ℂ D) :
    coordinateTangentMap f (γD.tangent Z) = γC.tangent (coordinateTangentMap f Z) := by
  apply (tangentFunctional_injective (A := C))
  apply LinearMap.ext
  intro x
  have ht (Z : AlgebraicGroupLieAlgebra ℂ D) (x : C) :
      tangentFunctional C (coordinateTangentMap f Z) x = tangentFunctional D Z (f x) :=
    LinearMap.congr_fun (coordinateTangentMap_functional f Z) x
  calc
    _ = tangentFunctional D (γD.tangent Z) (f x) := ht _ _
    _ = conj (tangentFunctional D Z (γD.equiv (f x))) :=
      (LinearMap.congr_fun (γD.functional_tangent Z) (f x)).symm
    _ = conj (tangentFunctional D Z (f (γC.equiv x))) := congrArg (fun y ↦ conj (tangentFunctional D Z y)) (hf x).symm
    _ = conj (tangentFunctional C (coordinateTangentMap f Z) (γC.equiv x)) :=
      congrArg conj (ht Z (γC.equiv x)).symm
    _ = _ := LinearMap.congr_fun (γC.functional_tangent (coordinateTangentMap f Z)) x

private def compact_restriction_conjugation {C D G : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [LieRing G] [LieAlgebra ℂ G] {P₀ : GKCoordinates C G} {Q₀ : GKCoordinates D G}
    (R₀ : GKCoordinates.CompactRestriction P₀ Q₀) (γ₀ : PairConjugation P₀)
    (δ : CoordinateConjugation D)
    (hcoord : ∀ x, R₀.coordinate (γ₀.coordinate.equiv x) = δ.equiv (R₀.coordinate x))
    (htangent : ∀ Z, R₀.tangent (δ.tangent Z) = γ₀.coordinate.tangent (R₀.tangent Z)) :
    PairConjugation Q₀ where
  coordinate := δ
  lie := γ₀.lie
  involutive := γ₀.involutive
  bracket := γ₀.bracket
  adjoint p Y := by
    have hact (f : D →ₐ[ℂ] ℂ) (Y : G) :
        atPoint f Q₀.adjoint Y = atPoint (f.comp R₀.coordinate.toAlgHom) P₀.adjoint Y := by
      change LinearMap.tensorComponent f.toLinearMap (Q₀.adjoint.coact Y) = _
      rw [LinearMap.congr_fun R₀.adjoint_eq Y]
      change LinearMap.tensorComponent f.toLinearMap
        (TensorProduct.map LinearMap.id R₀.coordinate.toCoalgHom.toLinearMap (P₀.adjoint.coact Y)) = _
      rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
      rfl
    have hp : (γ₀.coordinate.point (toConv (p.ofConv.comp R₀.coordinate.toAlgHom))).ofConv =
        (δ.point p).ofConv.comp R₀.coordinate.toAlgHom := by
      apply AlgHom.ext
      intro x
      change conj (p.ofConv (R₀.coordinate (γ₀.coordinate.equiv x))) =
        conj (p.ofConv (δ.equiv (R₀.coordinate x)))
      rw [hcoord]
    rw [hact, γ₀.adjoint, hp, ← hact]
  inclusion Z := by
    have hi (Z : AlgebraicGroupLieAlgebra ℂ D) : Q₀.inclusion Z = P₀.inclusion (R₀.tangent Z) :=
      DFunLike.congr_fun R₀.inclusion_eq Z
    calc
      _ = γ₀.lie (P₀.inclusion (R₀.tangent Z)) := congrArg γ₀.lie (hi Z)
      _ = P₀.inclusion (γ₀.coordinate.tangent (R₀.tangent Z)) := γ₀.inclusion _
      _ = P₀.inclusion (R₀.tangent (δ.tangent Z)) := congrArg P₀.inclusion (htangent Z).symm
      _ = _ := (hi (δ.tangent Z)).symm

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "κ" => realLieConjugation spR
local notation "γA" => CoordinateConjugation.complexification K

local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp

variable (c : Fin r → ℝ)
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "B" => ℂ ⊗[ℝ] L
local notation "γB" => CoordinateConjugation.complexification L
local notation "ρ" => compactLeviComplexRestriction r c
local notation "P" => originalCompactLeviAmbientPair r c

private theorem original_pair_coordinate : (originalSymplecticPairConjugation r).coordinate = γA := rfl

private theorem original_pair_lie : (originalSymplecticPairConjugation r).lie = κ := rfl


theorem compactLeviComplexRestriction_conjugation (x : A) :
    ρ ((γA).equiv x) = (γB).equiv (ρ x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [(γA).equiv.map_zero, map_zero, (γB).equiv.map_zero]
  | add x y hx hy =>
    calc
      _ = ρ ((γA).equiv x + (γA).equiv y) := congrArg ρ ((γA).equiv.map_add x y)
      _ = ρ ((γA).equiv x) + ρ ((γA).equiv y) := map_add ρ _ _
      _ = (γB).equiv (ρ x) + (γB).equiv (ρ y) := congrArg₂ (· + ·) hx hy
      _ = (γB).equiv (ρ x + ρ y) := ((γB).equiv.map_add (ρ x) (ρ y)).symm
      _ = _ := congrArg (fun b : B ↦ (γB).equiv b) ((ρ).toAlgHom.map_add x y).symm
  | tmul z x =>
    rw [CoordinateConjugation.complexification_tmul, compactLeviComplexRestriction_tmul,
      compactLeviComplexRestriction_tmul, CoordinateConjugation.complexification_tmul]

private theorem pullPoint_conjugation (f : B →ₐ[ℂ] ℂ) :
    ((γA).point (toConv (f.comp (ρ).toAlgHom))).ofConv =
      ((γB).point (toConv f)).ofConv.comp (ρ).toAlgHom := by
  apply AlgHom.ext
  intro x
  change conj (f (ρ ((γA).equiv x))) = conj (f ((γB).equiv (ρ x)))
  rw [compactLeviComplexRestriction_conjugation]

theorem compactLeviTangent_conjugation (Z : AlgebraicGroupLieAlgebra ℂ B) :
    coordinateTangentMap ρ ((γB).tangent Z) = (γA).tangent (coordinateTangentMap ρ Z) :=
  tangent_conjugation_natural ρ γA γB (compactLeviComplexRestriction_conjugation r c) Z

private theorem ambient_atPoint (f : B →ₐ[ℂ] ℂ) (Y : g) :
    atPoint f (P).adjoint Y =
      atPoint (f.comp (ρ).toAlgHom) (compactOriginalAdjoint r) Y := by
  change LinearMap.tensorComponent f.toLinearMap
    (TensorProduct.map LinearMap.id (ρ).toCoalgHom.toLinearMap ((compactOriginalAdjoint r).coact Y)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

/-- The original compact restriction retains the original real conjugations. -/
def originalCompactLeviAmbientConjugation : PairConjugation P :=
  compact_restriction_conjugation (originalCompactLeviRestriction r c)
    (originalSymplecticPairConjugation r) γB
    (compactLeviComplexRestriction_conjugation r c) (compactLeviTangent_conjugation r c)

/-- The original real form on the actual rotation Levi pair. -/
def originalRotationLeviPairConjugation
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c)) :
    PairConjugation (originalRotationLeviPair r c hB) :=
  (originalCompactLeviAmbientConjugation r c).restrictLie
    (originalRotationLeviLie r c).incl Subtype.val_injective rfl
      (originalRotationLeviPair_adjoint r c hB)
      (originalRotationLeviConjugation r c) (fun _ ↦ rfl)

end ClassicalFPP.SectionFour
