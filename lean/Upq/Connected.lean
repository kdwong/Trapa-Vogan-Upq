import Upq.Statement
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
import SharedGK.Modules.Structure
import ClassicalFPP.AdmissibleSchur
import ClassicalFPP.InvariantEnvelopingMultiplicity
import ClassicalFPP.AlgebraicCohomology
import AlgebraicFPP.UnitaryCompactConnected
import AlgebraicFPP.CoverLieEquivalence
import AlgebraicFPP.Symplectic.CyclicImage

/-! # Intertwining on the connected compact group -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ}

section
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {M : GKCoordinates B g} [R : M.Presentation]

/-- The complex algebraic group of the given pair is connected. -/
def ConnectedPair (_M : GKCoordinates B g) : Prop :=
  ∀ e : B, e * e = e → e = 0 ∨ e = 1

theorem finiteTangent (M : GKCoordinates B g) [R : M.Presentation] :
    FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := by
  let := R.pair.finite
  exact FiniteDimensional.of_injective M.inclusion.toLinearMap R.injective

namespace ConnectedPair
variable (h : ConnectedPair M)
  {Y Z : Representations.{0} M}

include h in
theorem intertwines (f : Y.V →ₗ[ℂ] Z.V) (hf : ∀ x y, f (Y.action x y) = Z.action x (f y)) :
    Y.Intertwines Z f := by
  let := finiteTangent M
  exact Representations.intertwines_of_lie h Y Z f hf

def stable (Y : Representations.{0} M) (S : Submodule ℂ Y.V) (hs : ∀ x v, v ∈ S → Y.action x v ∈ S) :
    Y.StableSubmodule := by
  let := finiteTangent M
  letI := Y.coaction
  exact ⟨lieStableSubcomoduleOfConnected R.separates h S
    (fun D v hv ↦ by simpa only [Y.differential] using! hs (M.inclusion D) v hv),hs⟩

end ConnectedPair
end

namespace CompactProduct
variable (G : UnitaryPair p q)

theorem connectedPair : ConnectedPair G.pair :=
  CompactFactor.unitary_connected G.coords.compact G.algebraic.separates

theorem intertwines {X Y : Representations.{0} G.pair} (f : X.V →ₗ[ℂ] Y.V)
    (h : ∀ Z v, f (X.action Z v) = Y.action Z (f v)) : X.Intertwines Y f :=
  (connectedPair G).intertwines f h

open UniversalEnvelopingAlgebra CategoryTheory
variable {X Y : Representations.{0} G.pair}
local notation "𝓤" => UniversalEnvelopingAlgebra ℂ (UnitaryMatrixLie p q)

/-- For a connected compact complexification, Lie stability implies stability
under the simultaneous action on the given Harish–Chandra pair. -/
def jointSubspace (S : Submodule ℂ X.V)
    (hS : ∀ Z v, v ∈ S → X.action Z v ∈ S) : Subrepresentation X.obj.ρ := by
  let := X.coaction
  let T := (connectedPair G).stable X S hS
  refine ⟨S,fun m v hv ↦ ?_⟩
  rw [← X.joint_eq]
  refine (Langlands.HarishChandra.stable (ρ := X.compactAction) (σ := X.lieAction)
    S ?_ (fun x _ hw ↦ hS x _ hw)).apply_mem_toSubmodule m hv
  rw [← X.action_coaction]
  intro k w hw
  rw [Submodule.mem_comap,G.algebraic.action_apply]
  exact T.carrier.rid_lTensor_coact_mem (G.algebraic.point k).toLinearMap hw

theorem stable_dichotomy (hi : X.IsIrreducible) (S : Submodule ℂ X.V)
    (hS : ∀ Z v, v ∈ S → X.action Z v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  have := hi.joint
  exact (eq_bot_or_eq_top (jointSubspace G S hS)).imp
    (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

abbrev orbit (X : Representations.{0} G.pair) := CyclicSpace.orbit (G.coords.matrixAction X)

/-- The matrix coordinates carry the given enveloping action to the matrix action. -/
theorem matrix_lift (X : Representations.{0} G.pair) (a : UniversalEnvelopingAlgebra ℂ G.g) :
    lift ℂ (G.coords.matrixAction X) (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ G.coords.lie a) =
      lift ℂ X.action a := by
  suffices h : (lift ℂ (G.coords.matrixAction X)).comp
      (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ G.coords.lie).toAlgHom = lift ℂ X.action from
    DFunLike.congr_fun h a
  apply (lift_unique ℂ _ _).mp
  funext x
  change lift ℂ (G.coords.matrixAction X) (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ G.coords.lie
    (ι ℂ x)) = X.action x
  rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι, lift_ι_apply]
  exact congrArg X.action (G.coords.lie.symm_apply_apply x)

theorem cyclic (hi : X.IsIrreducible) (x : X.V) (hx : x ≠ 0) :
    Function.Surjective (orbit G X x) := by
  let := finiteTangent G.pair
  let := X.envelopingModule
  have hs := X.enveloping_isSimpleModule_of_connected G.algebraic.separates (connectedPair G) hi
  intro y
  obtain ⟨a,ha⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp hs).2 x hx y
  exact ⟨_,(LinearMap.congr_fun (matrix_lift G X a) x).trans ha⟩

end CompactProduct
end Upq.Aq
end
