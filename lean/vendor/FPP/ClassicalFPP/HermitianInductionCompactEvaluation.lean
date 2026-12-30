import ClassicalFPP.CompletedRestrictionDualIso

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped ComplexConjugate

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

local notation "I" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "F" => restrictCompactFunctor r
local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ
local notation "b" => bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ
local notation "z" => restrictCompactZuckermanAdjunction r hP
local notation "dualR" => completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB
local notation "η" => hermitianRestrictionComparison r hP hQ γP hC γQ hB hLie hCoord (dualR)
local notation "δ" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord (b) (dualR)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- An equivariant compact Hom evaluates the actual Hermitian induction
comparison on every compact Hecke generator, without a projection threshold. -/
theorem hermitianInductionComparison_compactHomEvaluation
    (T : Representations.{u} P) (X : Representations.{u} Q)
    (f : T ⟶ (HP).obj (op ((I).obj X)))
    (u₀ : T.V) (x : X.V) (a₀ : CompactHecke.algebra D) :
    let u' := (ConjugateSpace.of T.V).symm
      (LinearMap.tensorComponent (CompactHecke.convolutionAntipode
        (a₀ : WithConv (C →ₗ[ℂ] ℂ))).ofConv
        (((conjugateFunctor γP hC).obj T).coact (ConjugateSpace.of T.V u₀)))
    let g := ((z).homEquiv T ((HQ).obj (op X))).symm (f ≫ (δ).hom.app (op X))
    restrictedHermitianEvaluation X γQ hB hQ (linearMap g u') x =
      restrictedHermitianEvaluation ((I).obj X) γP hC hP (linearMap f u₀)
        (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X
          (compactInclusion D hD hDfin P hP a₀) x) := by
  let V := (I).obj X
  let Y := T
  let g := ((z).homEquiv Y ((HQ).obj (op X))).symm (f ≫ (δ).hom.app (op X))
  let t : X ⟶ (HQ).obj (op ((F).obj Y)) := restrictedHermitianTranspose γQ hB hQ g
  let w : V ⟶ (HP).obj (op Y) := restrictedHermitianTranspose γP hC hP f
  let k := compactInclusion D hD hDfin P hP a₀
  let y := bernsteinTmul D hD hDfin S hS hSfin r hP hQ X k x
  let u' := (ConjugateSpace.of T.V).symm
    (LinearMap.tensorComponent (CompactHecke.convolutionAntipode
      (a₀ : WithConv (C →ₗ[ℂ] ℂ))).ofConv
      (((conjugateFunctor γP hC).obj T).coact (ConjugateSpace.of T.V u₀)))
  have ht : t = (b).homEquiv X ((HP).obj (op Y)) w ≫ (η).hom.app (op Y) := by
    have h := dualInductionComparison_transpose (b) (z)
      (restrictedHermitianDualAdjunction γP hC hP)
      (restrictedHermitianDualAdjunction γQ hB hQ) (η) Y (op X) f
    rw [Adjunction.comp_homEquiv] at h
    simp only [Equiv.symm_trans_apply] at h
    change (((restrictedHermitianDualAdjunction γQ hB hQ).homEquiv ((F).obj Y) (op X)).symm
        (((z).homEquiv Y ((HQ).obj (op X))).symm (f ≫ (δ).hom.app (op X)))).unop =
      (b).homEquiv X ((HP).obj (op Y))
        (((restrictedHermitianDualAdjunction γP hC hP).homEquiv Y (op V)).symm f).unop ≫
      (η).hom.app (op Y) at h
    rw [restrictedHermitianDualAdjunction_homEquiv_symm_unop,
      restrictedHermitianDualAdjunction_homEquiv_symm_unop] at h
    exact h
  have hmate : t ≫ (η).inv.app (op Y) = (b).homEquiv X ((HP).obj (op Y)) w := by
    rw [ht, Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  have hreg := bernsteinCompletedAdjunction_homEquiv_apply D hD hDfin S hS hSfin r hP hQ
    X ((HP).obj (op Y)) w x k
  have hval := completedHermitianRestriction_inv_compactEvaluation
    D hD hDfin S hS hSfin r hP hQ hC hB γP γQ hLie hCoord Y (linearMap t x) a₀ u₀
  have hcut := congrArg (fun j : X ⟶ (HP ⋙
    completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ).obj (op Y) ↦
      (((linearMap j x).val).val k)) hmate
  change restrictedHermitianEvaluation X γQ hB hQ (linearMap g u') x =
    restrictedHermitianEvaluation V γP hC hP (linearMap f u₀) y
  apply (starRingEnd ℂ).injective
  calc
    _ = restrictedHermitianEvaluation ((F).obj Y) γQ hB hQ (linearMap t x) u' :=
      (restrictedHermitianTranspose_evaluation γQ hB hQ g x u').symm
    _ = restrictedHermitianEvaluation Y γP hC hP
        (((linearMap (t ≫ (η).inv.app (op Y)) x).val).val k) u₀ := hval.symm
    _ = restrictedHermitianEvaluation Y γP hC hP (linearMap w y) u₀ :=
      congrArg (fun v ↦ restrictedHermitianEvaluation Y γP hC hP v u₀) (hcut.trans hreg)
    _ = _ := restrictedHermitianTranspose_evaluation γP hC hP f y u₀

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Hermitian comparison is characterized on a compact generator by
evaluation of the dualizing functional on that generator. The inverse
compact cut acts on the conjugate of the rational Hermitian dual. -/
theorem hermitianInductionComparison_compactEvaluation (X : Representations.{u} Q)
    (ξ : ((HP).obj (op ((I).obj X))).V) (x : X.V) (s : Finset ι) :
    let Y := (HP).obj (op ((I).obj X))
    let ξ' := (ConjugateSpace.of Y.V).symm
      (inverseCut D hD (conjugateModule Y γP hC).coaction s (ConjugateSpace.of Y.V ξ))
    let g := ((z).homEquiv Y ((HQ).obj (op X))).symm ((δ).hom.app (op X))
    restrictedHermitianEvaluation X γQ hB hQ (linearMap g ξ') x =
      restrictedHermitianEvaluation ((I).obj X) γP hC hP ξ
        (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X
          (compactInclusion D hD hDfin P hP (CompactHecke.localUnit D hD s)) x) := by
  intro Y ξ' g
  have h := hermitianInductionComparison_compactHomEvaluation
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB hLie hCoord
    Y X (𝟙 Y) ξ x (CompactHecke.localUnit D hD s)
  simp only [Category.id_comp, Representations.linearMap_id] at h
  convert h using 1 <;> rfl

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- When a compact inverse cut fixes the conjugate dual vector, the ordinary
Hermitian comparison evaluates on the original vector and the corresponding
compact inducing generator. -/
theorem hermitianInductionComparison_compactEvaluation_of_fixedCut
    (X : Representations.{u} Q) (ξ : ((HP).obj (op ((I).obj X))).V) (x : X.V) (s : Finset ι)
    (hξ : let Y := (HP).obj (op ((I).obj X))
      inverseCut D hD (conjugateModule Y γP hC).coaction s (ConjugateSpace.of Y.V ξ) =
        ConjugateSpace.of Y.V ξ) :
    let Y := (HP).obj (op ((I).obj X))
    let g := ((z).homEquiv Y ((HQ).obj (op X))).symm ((δ).hom.app (op X))
    restrictedHermitianEvaluation X γQ hB hQ (linearMap g ξ) x =
      restrictedHermitianEvaluation ((I).obj X) γP hC hP ξ
        (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X
          (compactInclusion D hD hDfin P hP (CompactHecke.localUnit D hD s)) x) := by
  intro Y g
  have h := hermitianInductionComparison_compactEvaluation D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB hLie hCoord X ξ x s
  have he : (ConjugateSpace.of Y.V).symm
      (inverseCut D hD (conjugateModule Y γP hC).coaction s (ConjugateSpace.of Y.V ξ)) = ξ :=
    (congrArg (ConjugateSpace.of Y.V).symm hξ).trans (LinearEquiv.symm_apply_apply _ ξ)
  exact (congrArg (fun v ↦ restrictedHermitianEvaluation X γQ hB hQ (linearMap g v) x) he).symm.trans h

end ClassicalFPP.PairHecke
