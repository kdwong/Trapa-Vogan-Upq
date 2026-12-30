import SharedGK.Modules.Basic
import SharedGK.Modules.Subpairs
import SharedGK.RationalRepresentations.Reductivity
import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.CompactAlgebraicCoordinateFunctional
import ClassicalFPP.PointTangentConjugation
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.ParabolicEnvelopingAction

/-! The actual ambient, restricted ambient, Levi and two parabolic pairs. -/
noncomputable section
open Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups LieAlgebra WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Points (A : Type) [CommRing A] [HopfAlgebra ℂ A] := WithConv (A →ₐ[ℂ] ℂ)

/-- Take all complex points. Reducedness follows from characteristic zero. -/
abbrev affine (A : Type) [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A] :
    ComplexAffineGroup (Points A) where
  Coord := A
  finiteType := inferInstance
  point := WithConv.equiv _
  point_one := rfl
  point_mul p q f := (regular_eval_atPoint p.ofConv q.ofConv f).symm
  separates := by
    let _ : IsReduced A := isReduced_finiteType_hopf
    intro f g h
    exact algebraicPointsSeparate_of_reduced_finiteType A f g fun p ↦ h (toConv p)

section General
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A]
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

attribute [local instance] counitAlgebra in
theorem conjugate (p : Points A) (D : AlgebraicGroupLieAlgebra ℂ A) :
    (affine A).IsConjugateTangent p D (conjugateTangent p D) := by
  intro f
  refine ⟨pointConjugation p f, fun x ↦ ?_, ?_⟩
  · exact congrArg (fun t : Points A ↦ t.ofConv f) (point_comp_pointConjugation p x)
  · let e := identityDerivationEquivLeftInvariant ℂ A
    change e.symm D (pointConjugation p f) = e.symm (conjugateTangent p D) f
    rw [conjugateTangent, LinearEquiv.symm_apply_apply]
    rfl

/-- A Harish-Chandra pair on all the complex points, with the prescribed
inclusion and adjoint representation. -/
abbrev of_pair (P : GKCoordinates A g) (hr : IsLinearlyReductive.{0} A)
    (hi : Function.Injective P.inclusion)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hd : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : g),
        coactComponent (tangentFunctional A D) x = ⁅P.inclusion D, x⁆)
    (he : ∀ (p : Points A) (D : AlgebraicGroupLieAlgebra ℂ A),
      atPoint p.ofConv P.adjoint (P.inclusion D) = P.inclusion (conjugateTangent p D)) :
    HarishChandraPair (Points A) g := by
  let G := affine A
  let _ := P.adjoint
  have diff (D : AlgebraicGroupLieAlgebra ℂ A) :
      G.HasDifferential (action G P.adjoint) D (ad ℂ g (P.inclusion D)) := by
    have eq : coactComponent (tangentFunctional A D) = ad ℂ g (P.inclusion D) :=
      LinearMap.ext fun x ↦ hd D x
    rw [← eq]
    exact hasDifferential G P.adjoint D
  exact
    { group := G
      reductive := reductive_of_linearlyReductive G hr
      finite := inferInstance
      embedding := P.inclusion
      injective := hi
      adjoint := action G P.adjoint
      rational := rational G P.adjoint
      map_lie := fun p ↦ atPoint_lie p.ofConv P.adjoint hb
      equivariant := fun p D ↦ ⟨conjugateTangent p D, conjugate p D, (he p D).symm⟩
      differential := diff }

end General

section Injectivity
universe u
variable {A₀ B : Type u} {g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝒜" => ℂ ⊗[ℝ] A₀

theorem restricted_injective : Function.Injective Q.ambientPair.inclusion := by
  intro X Y e
  rw [Q.ambient_inclusion] at e
  have eq : Q.compactInclusion X = Q.compactInclusion Y := P.injective_inclusion e
  apply tangentFunctional_injective
  ext b
  obtain ⟨a, rfl⟩ := Q.restriction_surjective b
  exact (LinearMap.congr_fun (Q.compact_differential X) a).symm.trans
    ((congrArg (fun Z ↦ tangentFunctional 𝒜 Z a) eq).trans
      (LinearMap.congr_fun (Q.compact_differential Y) a))

end Injectivity

section Parabolic
variable {A₀ B : Type} {g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝒜" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

abbrev ambient [Algebra.FiniteType ℂ 𝒜] (P : CartanPair A₀ g₀)
    (hr : IsLinearlyReductive.{0} 𝒜) : HarishChandraPair (Points 𝒜) 𝔤 :=
  of_pair P.pairCoordinates hr P.injective_inclusion P.preservesBracket P.adjoint_differential
    (P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
      (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)))

include Q in
theorem finiteType_levi [Algebra.FiniteType ℂ 𝒜] : Algebra.FiniteType ℂ B :=
  Algebra.FiniteType.of_surjective Q.restriction.toAlgHom Q.restriction_surjective

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

/-- The same ambient Lie algebra with the compact Levi acting. -/
abbrev restricted (hr : IsLinearlyReductive.{0} B) : HarishChandraPair (Points B) 𝔤 :=
  letI := finiteType_levi Q
  of_pair Q.ambientPair hr (restricted_injective Q) Q.ambient_preservesBracket
    Q.ambient_adjoint_differential
    (Q.ambientPair.inclusion_conjugateTangent Q.ambient_preservesBracket
      Q.ambient_adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)))

def ambientPresentation (P : CartanPair A₀ g₀) (hr : IsLinearlyReductive.{0} 𝒜) :
    P.pairCoordinates.Presentation :=
  present (ambient P hr) _ rfl rfl

variable (hr : IsLinearlyReductive.{0} B)

def restrictedPresentation : Q.ambientPair.Presentation :=
  present (restricted Q hr) _ rfl rfl

local notation "R" => restrictedPresentation Q hr

theorem leviStable : (restricted Q hr).Stable Q.l :=
  (R).stable Q.leviPair Q.levi_inclusion Q.levi_adjoint

theorem parabolicStable : (restricted Q hr).Stable Q.q :=
  (R).stable Q.parabolicPair Q.parabolic_inclusion Q.parabolic_adjoint

theorem oppositeStable : (restricted Q hr).Stable Q.oppositeParabolic :=
  (R).stable Q.oppositePair Q.opposite_inclusion Q.oppositePair_adjoint

def leviPresentation : Q.leviPair.Presentation :=
  (R).subalgebra Q.leviPair Q.levi_inclusion Q.levi_adjoint

def parabolicPresentation : Q.parabolicPair.Presentation :=
  (R).subalgebra Q.parabolicPair Q.parabolic_inclusion Q.parabolic_adjoint

def oppositePresentation : Q.oppositePair.Presentation :=
  (R).subalgebra Q.oppositePair Q.opposite_inclusion Q.oppositePair_adjoint

abbrev levi : HarishChandraPair (Points B) Q.l := (leviStable Q hr).pair

abbrev parabolic : HarishChandraPair (Points B) Q.q := (parabolicStable Q hr).pair

abbrev opposite : HarishChandraPair (Points B) Q.oppositeParabolic := (oppositeStable Q hr).pair

end Parabolic
end ClassicalFPP.ABPTV
