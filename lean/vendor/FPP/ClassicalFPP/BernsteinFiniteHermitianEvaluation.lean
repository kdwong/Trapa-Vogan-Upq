import ClassicalFPP.HermitianInductionCompactEvaluation
import ClassicalFPP.BernsteinFiniteHom

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite WithConv
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations
universe u
variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation]

/-- The rational Hermitian dual of a finite-dimensional module is finite dimensional. -/
theorem restrictedHermitianDual_finiteDimensional
    (γ : PairConjugation P) (hC : AlgebraicPointsSeparate C)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (U : Representations.{u} P) [FiniteDimensional ℂ U.V] :
    FiniteDimensional ℂ (restrictedHermitianDual U γ hC hP).V := by
  letI : FiniteDimensional ℂ (conjugateModule U γ hC).V :=
    Module.Finite.of_surjective (ConjugateSpace.of U.V).toLinearMap
      (ConjugateSpace.of U.V).surjective
  exact Module.Finite.equiv
    (restrictedDualFiniteEquiv (conjugateModule U γ hC).coaction hC).symm
end ClassicalFPP.Representations

namespace ClassicalFPP.PairHecke
universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))
  (U : Representations.{u} P) [FiniteDimensional ℂ U.V] (X : Representations.{u} Q)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ
local notation "Y" => Functor.obj (HP) (op U)
local notation "δ" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
  (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)
local notation "adj" => restrictCompactZuckermanAdjunction r hP

local instance finiteHermitianReciprocityTarget : FiniteDimensional ℂ (Y).V :=
  restrictedHermitianDual_finiteDimensional γP hC hP U

/-- Ordinary finite-target Bernstein reciprocity applied to the actual
Hermitian transpose agrees with evaluation of the original Hermitian mate. -/
theorem bernsteinFiniteHomEquiv_hermitianTranspose_evaluation
    (f : U ⟶ (HP).obj (op ((Ind).obj X))) (x : X.V) (v : U.V) :
    let g := ((adj).homEquiv U ((HQ).obj (op X))).symm (f ≫ (δ).hom.app (op X))
    restrictedHermitianEvaluation U γP hC hP
        (linearMap (bernsteinFiniteHomEquiv D hD hDfin S hS hSfin r hP hQ (Y) X
          (restrictedHermitianTranspose γP hC hP f)) x) v =
      conj (restrictedHermitianEvaluation X γQ hB hQ (linearMap g v) x) := by
  intro g
  let w := restrictedHermitianTranspose γP hC hP f
  let b := bernsteinFiniteHomEquiv D hD hDfin S hS hSfin r hP hQ (Y) X w
  obtain ⟨s₀, hs₀⟩ := exists_localUnit_pairAction D hD hDfin hP (Y) (linearMap b x)
  obtain ⟨s₁, hs₁⟩ := CompactHecke.inverseCut_eventually_id D hD
    (conjugateModule U γP hC).coaction (ConjugateSpace.of U.V v)
  let s := s₀ ∪ s₁
  let k := compactInclusion D hD hDfin P hP (CompactHecke.localUnit D hD s)
  have hfix : action D hD hDfin hP (Y) k (linearMap b x) = linearMap b x := by
    exact hs₀ s Finset.subset_union_left
  have hb : linearMap b x = linearMap w
      (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X k x) :=
    hfix.symm.trans (bernsteinFiniteHomEquiv_apply D hD hDfin S hS hSfin
      r hP hQ (Y) X w x k)
  have harg : (ConjugateSpace.of U.V).symm
      (CompactHecke.inverseCut D hD (conjugateModule U γP hC).coaction s
        (ConjugateSpace.of U.V v)) = v :=
    (congrArg (ConjugateSpace.of U.V).symm (hs₁ s Finset.subset_union_right)).trans
      (LinearEquiv.symm_apply_apply _ v)
  have he := hermitianInductionComparison_compactHomEvaluation D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB hLie hCoord U X f v x (CompactHecke.localUnit D hD s)
  change restrictedHermitianEvaluation X γQ hB hQ
      (linearMap g ((ConjugateSpace.of U.V).symm
        (CompactHecke.inverseCut D hD (conjugateModule U γP hC).coaction s
          (ConjugateSpace.of U.V v)))) x =
    restrictedHermitianEvaluation ((Ind).obj X) γP hC hP (linearMap f v)
      (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X k x) at he
  rw [harg] at he
  exact (congrArg (fun z ↦ restrictedHermitianEvaluation U γP hC hP z v) hb).trans
    ((restrictedHermitianTranspose_evaluation γP hC hP f _ v).trans
      (congrArg (starRingEnd ℂ) he.symm))
/-- When the original Zuckerman counit is the Hermitian transpose of a
prescribed coefficient morphism, ordinary Bernstein reciprocity recovers
that same coefficient evaluation exactly. -/
theorem bernsteinFiniteHomEquiv_hermitianMate_evaluation
    (θ : X ⟶ (HQ).obj (op (restrictCompact r U)))
    (q : U ⟶ (zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap).obj
      ((HQ).obj (op X)))
    (hq : (restrictCompactFunctor r).map q ≫ (adj).counit.app ((HQ).obj (op X)) =
      restrictedHermitianTranspose γQ hB hQ θ)
    (x : X.V) (v : U.V) :
    let Φ := q ≫ (δ).inv.app (op X)
    restrictedHermitianEvaluation U γP hC hP
        (linearMap (bernsteinFiniteHomEquiv D hD hDfin S hS hSfin r hP hQ (Y) X
          (restrictedHermitianTranspose γP hC hP Φ)) x) v =
      restrictedHermitianEvaluation (restrictCompact r U) γQ hB hQ (linearMap θ x) v := by
  have h := bernsteinFiniteHomEquiv_hermitianTranspose_evaluation D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB hLie hCoord U X (q ≫ (δ).inv.app (op X)) x v
  have hf : (q ≫ (δ).inv.app (op X)) ≫ (δ).hom.app (op X) = q := by
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id q
  have hg : ((adj).homEquiv U ((HQ).obj (op X))).symm
      ((q ≫ (δ).inv.app (op X)) ≫ (δ).hom.app (op X)) =
      restrictedHermitianTranspose γQ hB hQ θ := by
    rw [hf, Adjunction.homEquiv_counit]
    exact hq
  rw [hg] at h
  exact h.trans ((congrArg (starRingEnd ℂ)
    (restrictedHermitianTranspose_evaluation γQ hB hQ θ v x)).trans (Complex.conj_conj _))

end ClassicalFPP.PairHecke
