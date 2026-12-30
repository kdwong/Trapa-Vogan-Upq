import ClassicalFPP.ProductPairRestrictions
import ClassicalFPP.CentralFactorEvaluation
import ClassicalFPP.PairTensor
import ClassicalFPP.PairRestrictedDualRestriction

/-! The complementary enveloping action on a restricted product module. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open TauCeti.UniversalEnvelopingAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

universe u

variable {C D g h : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

private theorem enveloping_action_atPoint_of_fixed
    {P : GKCoordinates C g} [P.Presentation] (X : Representations.{u} P) (k : C →ₐ[ℂ] ℂ) (j : h →ₗ⁅ℂ⁆ g)
    (hj : ∀ y, atPoint k P.adjoint (j y) = j y) (u : U h) (v : X.V) :
    atPoint k X.coaction (ρ X.action (Umap j u) v) =
      ρ X.action (Umap j u) (atPoint k X.coaction v) := by
  let A := (ρ X.action).comp (Umap j)
  change atPoint k X.coaction (A u v) = A u (atPoint k X.coaction v)
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» y =>
    have hA : A (ι y) = X.action (j y) := by
      simp only [A, AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι,
        UniversalEnvelopingAlgebra.lift_ι_apply]
    rw [hA, X.atPoint_action, hj]
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_one, LinearMap.smul_apply,
      Module.End.one_apply, map_smul]
  | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
  | mul u w hu hw => simp only [map_mul, Module.End.mul_apply, hu, hw]

variable {P : GKCoordinates C (g × h)} [P.Presentation] (X : Representations.{u} P)

/-- The enveloping action of the second Lie factor is an endomorphism
of the module restricted to the first algebraic pair. -/
theorem rightEnvelopingAction_intertwines_leftProductRestriction
    (Q : GKCoordinates D g) [R : Q.Presentation] (r : GKCoordinates.CompactRestriction P (leftProductPair (h := h) Q))
    (hD : AlgebraicPointsSeparate D) (u : U h) :
    (leftProductPairRestriction Q r X).Intertwines (leftProductPairRestriction Q r X)
      (ρ X.action (Umap (LieHom.inr ℂ g h) u)) := by
  refine ⟨?_, ?_⟩
  · intro z v
    have hh := ((envelopingProductFactors_commute (ι z) u).symm.map (ρ X.action)).eq
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply] at hh
    exact LinearMap.congr_fun hh v
  · symm
    apply colinear_of_algebraicPoints hD
    intro k v
    let F := ρ X.action (Umap (LieHom.inr ℂ g h) u)
    change F (atPoint k (leftProductPairRestriction Q r X).coaction v) =
      atPoint k (leftProductPairRestriction Q r X).coaction (F v)
    have e : (leftProductPairRestriction Q r X).coaction =
        corestrictRationalComodule r.coordinate.toCoalgHom X.coaction :=
      R.action_injective (Representations.action_coaction (leftProductPairRestriction Q r X))
    rw [e,
      SectionFour.pairCoordinate_corestrict_atPoint, SectionFour.pairCoordinate_corestrict_atPoint]
    exact (enveloping_action_atPoint_of_fixed X (k.comp r.coordinate.toAlgHom)
      (LieHom.inr ℂ g h) (leftProductPairRestriction_mixed_adjoint Q r k) u v).symm

/-- The enveloping action of the first Lie factor is an endomorphism
of the module restricted to the second algebraic pair. -/
theorem leftEnvelopingAction_intertwines_rightProductRestriction
    (Q : GKCoordinates D h) [R : Q.Presentation] (r : GKCoordinates.CompactRestriction P (rightProductPair (g := g) Q))
    (hD : AlgebraicPointsSeparate D) (u : U g) :
    (rightProductPairRestriction Q r X).Intertwines (rightProductPairRestriction Q r X)
      (ρ X.action (Umap (LieHom.inl ℂ g h) u)) := by
  refine ⟨?_, ?_⟩
  · intro z v
    have hh := ((envelopingProductFactors_commute u (ι z)).map (ρ X.action)).eq
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply] at hh
    exact LinearMap.congr_fun hh v
  · symm
    apply colinear_of_algebraicPoints hD
    intro k v
    let F := ρ X.action (Umap (LieHom.inl ℂ g h) u)
    change F (atPoint k (rightProductPairRestriction Q r X).coaction v) =
      atPoint k (rightProductPairRestriction Q r X).coaction (F v)
    have e : (rightProductPairRestriction Q r X).coaction =
        corestrictRationalComodule r.coordinate.toCoalgHom X.coaction :=
      R.action_injective (Representations.action_coaction (rightProductPairRestriction Q r X))
    rw [e,
      SectionFour.pairCoordinate_corestrict_atPoint, SectionFour.pairCoordinate_corestrict_atPoint]
    exact (enveloping_action_atPoint_of_fixed X (k.comp r.coordinate.toAlgHom)
      (LieHom.inl ℂ g h) (rightProductPairRestriction_mixed_adjoint Q r k) u v).symm

end ClassicalFPP
