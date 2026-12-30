import ClassicalFPP.PointTangentConjugation
import SharedGK.Modules.Subpairs
import ClassicalFPP.RationalCoinduction
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.PairHeckeRestriction
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.CartanPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀)

local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

private def compactTangentInclusion : AlgebraicGroupLieAlgebra ℂ Coord →ₗ⁅ℂ⁆ P.k :=
  (LieEquiv.ofEq P.inclusion.range P.k (congrArg SetLike.coe P.range_eq_fixed)).toLieHom.comp
    P.inclusion.rangeRestrict

theorem compactLie_atPoint_mem (p : Coord →ₐ[ℂ] ℂ) {x : 𝔤} (hx : x ∈ P.k) :
    atPoint p P.adjoint x ∈ P.k := by
  have hx' : x ∈ P.inclusion.range := P.range_eq_fixed.symm ▸ hx
  obtain ⟨D, rfl⟩ := hx'
  have he := P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
    (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)) (toConv p) D
  have h : P.inclusion (conjugateTangent (toConv p) D) ∈ P.inclusion.range :=
    P.inclusion.mem_range_self _
  have hk : P.inclusion (conjugateTangent (toConv p) D) ∈ P.k := by
    rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
    exact h
  exact he.symm ▸ hk

private def compactAdjointSubcomodule (hC : AlgebraicPointsSeparate Coord) :
    letI := P.adjoint
    TauCeti.Subcomodule ℂ Coord 𝔤 :=
  subcomoduleOfAlgebraicPoints hC P.adjoint P.k.toSubmodule
    (fun p _ hx ↦ P.compactLie_atPoint_mem p hx)

/-- The compact Lie algebra and the original compact group form an algebraic pair. -/
def compactLiePair (hC : AlgebraicPointsSeparate Coord) : GKCoordinates Coord P.k where
  inclusion := P.compactTangentInclusion
  adjoint :=
    let _ := P.adjoint
    TauCeti.Subcomodule.instComodule (P.compactAdjointSubcomodule hC)

theorem compactLiePair_inclusion (hC : AlgebraicPointsSeparate Coord) :
    P.k.incl.comp (P.compactLiePair hC).inclusion = P.inclusion := by
  apply LieHom.ext
  intro D
  rfl

theorem compactLiePair_full (hC : AlgebraicPointsSeparate Coord) :
    Function.Surjective (P.compactLiePair hC).inclusion :=
  (LieEquiv.ofEq P.inclusion.range P.k (congrArg SetLike.coe P.range_eq_fixed)).surjective.comp
    P.inclusion.surjective_rangeRestrict

theorem compactLiePair_adjoint (hC : AlgebraicPointsSeparate Coord) :
    (P.k.incl.toLinearMap.rTensor Coord).comp (P.compactLiePair hC).adjoint.coact =
      P.pairCoordinates.adjoint.coact.comp P.k.incl.toLinearMap :=
  let _ := P.adjoint
  (TauCeti.Subcomodule.subtype (P.compactAdjointSubcomodule hC)).map_coact

theorem compactLiePair_preservesBracket (hC : AlgebraicPointsSeparate Coord) :
    EnvelopingCoaction.PreservesBracket (P.compactLiePair hC).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ P.preservesBracket P.k.incl
    Subtype.val_injective (P.compactLiePair_adjoint hC)

instance compactPresentation (hC : AlgebraicPointsSeparate Coord)
    [R : P.pairCoordinates.Presentation] : (P.compactLiePair hC).Presentation :=
  R.subalgebra _ (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

end ClassicalFPP.CartanPair
