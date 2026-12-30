import AlgebraicFPP.InductionStageRestriction
import AlgebraicFPP.InductionStageTangent
import Upq.Aq.RowProjection
import Upq.Aq.CoordinatesMap
import ClassicalFPP.BlockTangentComplement
import Upq.Aq.Section

/-! # The compact pair and the tangent space of the compact Levi -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

/-! ## The full compact Lie algebra in the ambient pair -/

attribute [local instance] AlgHom.convGroup

namespace Rows
variable (G : UnitaryPair p q)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

def diag (t : Fin (p+q) → ℂ) : compactLie G :=
  ⟨G.coords.lie.symm (Matrix.diagonal t),by
    apply (compact_iff G _).mpr
    rw [G.coords.lie.apply_symm_apply]
    exact fun _ _ h ↦ Matrix.diagonal_apply_ne _ (fun he ↦ h (by rw [he]))⟩

theorem diag_matrix (t : Fin (p+q) → ℂ) :
    G.coords.lie (diag G t).val = Matrix.diagonal t := G.coords.lie.apply_symm_apply _

end Rows

section
open Rows
namespace Parabolic
attribute [local instance] AlgHom.convGroup
variable (P : Parabolic G J)
local notation "𝔨" => compactLie G
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

/-! ## Restricting the ambient and compact pairs to the Levi group -/

def compactAtLevi : GKCoordinates P.B 𝔨 :=
  P.N.stage.restrictedCompactPair

def compactRestriction : GKCoordinates.CompactRestriction (Rows.pair G) P.compactAtLevi :=
  P.N.stage.compactLieRestriction


theorem compactAtLevi_incl : (𝔨).incl.comp P.compactAtLevi.inclusion =
    P.N.ambientPair.inclusion :=
  G.pair.tangentImagePair_restrict_inclusion G.algebraic.separates
    G.algebraic.equivariance P.N.compact

theorem compactAtLevi_adj : ((𝔨).incl.toLinearMap.rTensor P.B).comp
    P.compactAtLevi.adjoint.coact = P.N.ambientPair.adjoint.coact.comp (𝔨).incl.toLinearMap :=
  G.pair.tangentImagePair_restrict_adjoint G.algebraic.separates
    G.algebraic.equivariance P.N.compact

instance compactAtLeviPresentation : P.compactAtLevi.Presentation :=
  P.N.stage.restrictedCompactPresentation

abbrev compactLevi := P.N.stage.compactLeviImage

theorem mem_compactLevi (x : 𝔨) : x ∈ P.compactLevi ↔ x.val ∈ P.levi := by
  refine (P.N.stage.mem_compactLeviImage x).trans ⟨?_,?_⟩
  · rintro ⟨D,hD⟩
    change P.N.ambientPair.inclusion D = x.val at hD
    rw [← hD,← P.levi_inclusion]
    exact (P.pair.inclusion D).property
  intro hx
  obtain ⟨X,hX⟩ := x.property
  let S : Set (𝒜) := {a | ∃ i j, P.layout.block i ≠ P.layout.block j ∧
    a = G.coords.compactCoordinateMatrix i j}
  obtain ⟨D,hD⟩ := (mem_tangentRange_iff_annihilates_generators P.N.compact.coordinate P.onto
    (Subtype.val : S → 𝒜) (by rw [Subtype.range_coe]; exact P.ideal) X).mpr (by
      rintro ⟨_,i,j,hij,rfl⟩
      change tangentFunctional (𝒜) X (G.coords.compactCoordinateMatrix i j) = 0
      rw [← MatrixPair.tangent,show G.pair.inclusion X = x.val from hX]
      exact (P.levi_entries _).mp hx i j hij)
  refine ⟨D,?_⟩
  change P.N.ambientPair.inclusion D = x.val
  rw [← LieHom.congr_fun P.levi_inclusion]
  exact (P.tangent_inclusion D).trans ((congrArg G.pair.inclusion hD).trans hX)

def inLevi (x : P.compactLevi) : P.levi := ⟨x.val.val,(P.mem_compactLevi _).mp x.property⟩

def compactDiagonal (t : Fin (p+q) → ℂ) : P.compactLevi :=
  ⟨diag G t,(P.mem_compactLevi _).mpr (P.lieDiagonal t).property⟩

/-! ## The compact Levi pair and surjectivity of its tangent map -/

def compactLeviPair : GKCoordinates P.B P.compactLevi :=
  P.compactAtLevi.tangentImagePair P.leviPresentation.separates
    P.compactAtLeviPresentation.equivariance

theorem compactLevi_incl : P.compactLevi.incl.comp P.compactLeviPair.inclusion =
    P.compactAtLevi.inclusion := rfl

theorem compactLevi_adj : (P.compactLevi.incl.toLinearMap.rTensor P.B).comp
    P.compactLeviPair.adjoint.coact =
    P.compactAtLevi.adjoint.coact.comp P.compactLevi.incl.toLinearMap :=
  P.compactAtLevi.tangentImagePair_adjoint P.leviPresentation.separates
    P.compactAtLeviPresentation.equivariance

instance compactLeviPresentation : P.compactLeviPair.Presentation :=
  P.compactAtLevi.tangentImagePresentation P.leviPresentation.separates
    P.compactAtLeviPresentation.equivariance

theorem compactLevi_full : Function.Surjective P.compactLeviPair.inclusion :=
  P.compactAtLevi.inclusion.surjective_rangeRestrict

end Parabolic
end

end Upq.Aq

end
