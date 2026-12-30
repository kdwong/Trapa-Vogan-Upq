import SharedGK.Modules.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Algebraic joint modules need neither admissibility nor finite generation.
Injective resolutions for cohomological induction are taken in this larger
class of modules. -/

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

namespace Representations

variable {A B g h : Type*} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]

/-- A linear map from the restriction of `X` to `Y` intertwines the Lie
action pulled back by `j` and the coaction corestricted by `r`. -/
def IntertwinesRestriction (j : h →ₗ⁅ℂ⁆ g) (r : A →ₗ[ℂ] B)
    (X : Representations.{u} P) (Y : Representations.{u} Q) (f : X.V →ₗ[ℂ] Y.V) : Prop :=
  (∀ Z v, f (X.action (j Z) v) = Y.action Z (f v)) ∧
    Y.coact.comp f = (TensorProduct.map f r).comp X.coact

abbrev Intertwines (X Y : Representations.{u} P) (f : X.V →ₗ[ℂ] Y.V) : Prop :=
  IntertwinesRestriction LieHom.id LinearMap.id X Y f

/-- Injectivity in the category of all modules for the pair. -/
def IsInjective (I : Representations.{u} P) : Prop :=
  ∀ (X Y : Representations.{u} P) (i : X.V →ₗ[ℂ] Y.V) (f : X.V →ₗ[ℂ] I.V),
    X.Intertwines Y i → Function.Injective i → X.Intertwines I f →
    ∃ F : Y.V →ₗ[ℂ] I.V, Y.Intertwines I F ∧ F.comp i = f

/-- A cochain complex of modules for one pair, indexed in nonnegative degree. -/
structure Cochain (P : GKCoordinates A g) [P.Presentation] where
  term : ℕ → Representations.{u} P
  d : ∀ n, (term n).V →ₗ[ℂ] (term (n + 1)).V
  intertwines : ∀ n, (term n).Intertwines (term (n + 1)) (d n)
  square_zero : ∀ n, (d (n + 1)).comp (d n) = 0

/-- An injective resolution is an exact augmented cochain complex with
injective terms. Exactness is taken on the underlying complex vector spaces. -/
structure InjectiveResolution (X : Representations.{u} P) extends Cochain.{u} P where
  augmentation : X.V →ₗ[ℂ] (term 0).V
  augmentation_intertwines : X.Intertwines (term 0) augmentation
  augmentation_injective : Function.Injective augmentation
  exact_zero : LinearMap.range augmentation = LinearMap.ker (d 0)
  exact_succ : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1))
  injective : ∀ n, (term n).IsInjective

namespace Cochain

variable (J : Cochain.{u} P)

def boundaries : (n : ℕ) → Submodule ℂ (J.term n).V
  | 0 => ⊥
  | n + 1 => LinearMap.range (J.d n)

/-- `X` realizes the cohomology in degree `n` if it is the quotient of the
cycles by the boundaries, with the induced Lie action and coaction. -/
def IsCohomology (n : ℕ) (X : Representations.{u} P) : Prop :=
  ∃ (Z : Representations.{u} P) (i : Z.V →ₗ[ℂ] (J.term n).V) (p : Z.V →ₗ[ℂ] X.V),
    Z.Intertwines (J.term n) i ∧ Z.Intertwines X p ∧
    Function.Injective i ∧ LinearMap.range i = LinearMap.ker (J.d n) ∧
    Function.Surjective p ∧ LinearMap.ker p = (J.boundaries n).comap i

end Cochain

/-- Algebraic parabolic coinduction is the right adjoint to restriction
from the ambient Lie algebra to the parabolic with the compact group fixed.
The counit is evaluation at the unit of the enveloping algebra. -/
def IsCoinduced {Q : GKCoordinates A h} [Q.Presentation] (j : h →ₗ⁅ℂ⁆ g)
    (Z : Representations.{u} Q) (M : Representations.{u} P) : Prop :=
  ∃ e : M.V →ₗ[ℂ] Z.V,
    IntertwinesRestriction j LinearMap.id M Z e ∧
    ∀ (Y : Representations.{u} P) (f : Y.V →ₗ[ℂ] Z.V),
      IntertwinesRestriction j LinearMap.id Y Z f →
      ∃! F : Y.V →ₗ[ℂ] M.V, Y.Intertwines M F ∧ e.comp F = f

/-- The algebraic Zuckerman functor is the right adjoint to restricting the
compact group at fixed ambient Lie algebra. -/
def IsZuckerman {Q : GKCoordinates B g} [Q.Presentation] (r : A →ₗ[ℂ] B)
    (M : Representations.{u} Q) (N : Representations.{u} P) (e : N.V →ₗ[ℂ] M.V) : Prop :=
  IntertwinesRestriction LieHom.id r N M e ∧
  ∀ (Y : Representations.{u} P) (f : Y.V →ₗ[ℂ] M.V),
    IntertwinesRestriction LieHom.id r Y M f →
    ∃! F : Y.V →ₗ[ℂ] N.V, Y.Intertwines N F ∧ e.comp F = f

/-- The relational definition of the right-derived Zuckerman functor.
The complex `J` is obtained by applying the adjunction termwise to an
injective resolution, with the induced differentials. -/
def IsDerivedZuckerman {Q : GKCoordinates B g} [Q.Presentation] (r : A →ₗ[ℂ] B) (n : ℕ)
    (M : Representations.{u} Q) (X : Representations.{u} P) : Prop :=
  ∃ (I : InjectiveResolution.{u} M) (J : Cochain.{u} P)
    (e : ∀ j, (J.term j).V →ₗ[ℂ] (I.term j).V),
    (∀ j, IsZuckerman r (I.term j) (J.term j) (e j)) ∧
    (∀ j, (e (j + 1)).comp (J.d j) = (I.d j).comp (e j)) ∧
    J.IsCohomology n X

end Representations

end ClassicalFPP
