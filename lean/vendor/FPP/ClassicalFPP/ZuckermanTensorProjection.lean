import ClassicalFPP.PairRestrictedDualRestriction
import ClassicalFPP.PairTensorAdjunction
import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.RightDerivedProjection
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local reducible] Langlands.HarishChandra.ofActions

universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P)

local notation "Res" => restrictCompactFunctor r
local notation "T₀" => restrictCompact r T
local notation "F" => tensorRight T hC
local notation "F₀" => tensorRight T₀ hB

/-- Compact restriction preserves the diagonal tensor product actions. -/
def restrictCompactTensorIso : F ⋙ Res ≅ Res ⋙ F₀ :=
  NatIso.ofComponents (fun X ↦ by
    refine isoOfLinearEquiv (LinearEquiv.refl ℂ (X.V ⊗[ℂ] T.V)) ⟨fun _ _ ↦ rfl, ?_⟩
    symm
    apply colinear_of_algebraicPoints hB
    intro p z
    have hp : atPoint p ((F ⋙ Res).obj X).coaction = atPoint p ((Res ⋙ F₀).obj X).coaction := by
      apply TensorProduct.ext'
      intro x t
      change atPoint p (restrictCompact r (tensorProduct X T hC)).coaction (x ⊗ₜ[ℂ] t) =
        atPoint p (tensorProduct (restrictCompact r X) T₀ hB).coaction (x ⊗ₜ[ℂ] t)
      let q := p.comp r.coordinate.toAlgHom
      exact (restrictCompact_atPoint r (tensorProduct X T hC) p _).trans
        ((tensorProduct_atPoint hC X T q x t).trans
          ((congrArg₂ (fun (a : X.V) (b : T.V) ↦ a ⊗ₜ[ℂ] b)
            (restrictCompact_atPoint r X p x).symm (restrictCompact_atPoint r T p t).symm).trans
            (tensorProduct_atPoint hB (restrictCompact r X) T₀ p x t).symm))
    exact LinearMap.congr_fun hp z) (fun _ ↦ hom_ext rfl)

variable [FiniteDimensional ℂ T.V]

local instance restrictCompact_finiteDimensional : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB T₀) hB

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap

set_option maxHeartbeats 800000 in
/-- The Zuckerman functor commutes with tensoring by the dual of a
finite-dimensional ambient module, using its restriction on the source. -/
def zuckermanTensorDualIso : Γ ⋙ G ≅ G₀ ⋙ Γ := by
  let adj := restrictCompactZuckermanAdjunction r hP
  let a := (tensorDualAdjunction hC T).comp adj
  let b := adj.comp (tensorDualAdjunction hB T₀)
  exact (a.ofNatIsoLeft (restrictCompactTensorIso r hC hB T)).rightAdjointUniq b


local instance tensorDual_preservesInjectives : (G₀).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (tensorDualAdjunction hB T₀)

/-- Tensoring an injective resolution by the restricted dual coefficient computes
the right derived functor on the corresponding tensor product. -/
def zuckermanTensorDualResolution (Y : Representations.{u} Q) (I : CategoryTheory.InjectiveResolution Y) :
    CategoryTheory.InjectiveResolution ((G₀).obj Y) :=
  RightDerived.mapInjectiveResolution (G₀) I

set_option maxHeartbeats 800000 in
/-- The projection formula for the right derived Zuckerman functors. -/
def zuckermanDerivedTensorDualIsoObj (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (Y : Representations.{u} Q) (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    (G).obj ((zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n).obj Y) ≅
      (zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n).obj ((G₀).obj Y) := by
  letI := enoughInjectives hQ
  exact RightDerived.projectionIsoObj Γ G G₀ (zuckermanTensorDualIso r hC hB T hP) n I

/-- The projection formula is an isomorphism of functors in every degree. -/
def zuckermanDerivedTensorDualIso (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) (n : ℕ) :
    zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n ⋙ G ≅
      G₀ ⋙ zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n := by
  letI := enoughInjectives hQ
  exact RightDerived.projectionIso Γ G G₀ (zuckermanTensorDualIso r hC hB T hP) n

end ClassicalFPP.Representations
