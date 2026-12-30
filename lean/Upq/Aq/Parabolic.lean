import Upq.Aq.CompactProduct
import AlgebraicFPP.ConnectedAlgebraicCover
import AlgebraicFPP.ConnectedSubpair
import AlgebraicFPP.Symplectic.ClosedSubpairs
import AlgebraicFPP.Symplectic.ProjectionFromPresentation

/-! # Algebraic presentations of the Levi and parabolic pairs -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] AlgHom.convGroup

instance {p q : ℕ} (G : UnitaryPair p q) : FiniteDimensional ℂ G.g :=
  G.algebraic.pair.finite

namespace Realized
variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q}
  {d : Layout J p q} {B : Type} [CommRing B] [HopfAlgebra ℂ B] (L : Realized d G B)
open Layout

theorem conjugate (k : WithConv (B →ₐ[ℂ] ℂ)) (x : G.g) :
    G.coords.lie (atPoint k.ofConv L.ambient.adjoint x) =
      L.matrix k * G.coords.lie x * L.matrix k⁻¹ := by
  unfold matrix
  rw [map_inv L.points k,← MatrixPair.adjoint]
  exact congrArg G.coords.lie (ABPTV.compactPullback_point G.pair L.restrict k x)

instance ambientPresentation : L.ambient.Presentation := by
  letI := Layout.finite_type G
  exact ABPTV.compactPullbackPresentation G.pair L.restrict G.algebraic L.surj L.separates L.reductive

open UnitaryMatrixCoordinates

/-- The compact centralizer is connected. Thus containment of its Lie algebra
suffices for invariance of either subalgebra. -/
theorem stable (U : LieSubalgebra ℂ G.g) (hU : ∀ D, L.ambient.inclusion D ∈ U) :
    StableLie L.ambient U := by
  obtain ⟨Q,⟨R⟩,hi⟩ := CompactFactor.connected_subpair L.ambient U L.separates L.connected hU
  let := finiteTangent Q
  have e : U.incl.comp Q.inclusion = L.ambient.inclusion := DFunLike.ext _ _ hi
  exact StableLie.of_inclusion Q ⟨e,GKCoordinates.inclusion_adjoint Q L.ambient L.connected U.incl e⟩

theorem stableLevi : StableLie L.ambient (d.diag G) :=
  L.stable _ L.ambient_inclusion

theorem stableUpper : StableLie L.ambient (d.upper G) :=
  L.stable _ fun D ↦ supported.extend (R := (· ≤ ·)) (fun _ ↦ le_rfl) (L.ambient_inclusion D)

def levi : GKCoordinates B (d.diag G) := L.stableLevi.pair
def upper : GKCoordinates B (d.upper G) := L.stableUpper.pair

instance leviPresentation : L.levi.Presentation := L.stableLevi.presentation
instance upperPresentation : L.upper.Presentation := L.stableUpper.presentation

theorem levi_point (k : B →ₐ[ℂ] ℂ) (x : d.diag G) :
    (atPoint k L.levi.adjoint x).val = atPoint k L.ambient.adjoint x.val :=
  PairLieInclusion.point L.stableLevi.inclusion k x

theorem projection_inclusion :
    (d.projection G).comp L.upper.inclusion = L.levi.inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.ext
  change G.coords.lie.symm (d.truncate (G.coords.lie (L.ambient.inclusion D))) = L.ambient.inclusion D
  rw [d.truncate_eq (L.ambient_inclusion D),G.coords.lie.symm_apply_apply]

theorem projection_adjoint :
    ((d.projection G).toLinearMap.rTensor B).comp L.upper.adjoint.coact =
      L.levi.adjoint.coact.comp (d.projection G).toLinearMap := by
  let := finiteTangent L.upper
  exact GKCoordinates.inclusion_adjoint L.upper L.levi L.connected (d.projection G)
    L.projection_inclusion

def data : RelativeNormalizedInductionData G.pair L.levi :=
  relativeDataFromPresentation G.pair L.levi L.ambient L.compact (d.upper G) L.upper
    L.stableUpper.inclusion.1 L.stableUpper.inclusion.2 (d.projection G) L.projection_inclusion
    L.projection_adjoint

/-- The standard ordered parabolic in the original pair. -/
def parabolic : Parabolic G J where
  layout := d
  B := B
  levi := d.diag G
  pair := L.levi
  N := L.data
  onto := L.surj
  ideal := L.ker
  levi_entries _ := Iff.rfl
  parabolic_entries := d.mem_upper G
  projection_entries x i j := congrArg (fun z : UnitaryMatrixLie p q ↦ z i j)
    (d.project_matrix G x)
  levi_inclusion := L.stableLevi.inclusion.1
  levi_adjoint := L.stableLevi.inclusion.2

end Realized
end Upq.Aq

end
