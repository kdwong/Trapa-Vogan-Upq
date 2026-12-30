import ClassicalFPP.BernsteinAdjunction
import ClassicalFPP.PairDualCompletionRestriction
import ClassicalFPP.PairDualHeckeCompletionNatural
import ClassicalFPP.HermitianInductionComparison
import ClassicalFPP.BernsteinHermitianDerivedComparison

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule ClassicalFPP.Representations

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
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)

local notation "Res" => restrictCompactFunctor r
local notation "CR" => completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DP" => restrictedDualFunctor hC hP
local notation "DQ" => restrictedDualFunctor hB hQ
local notation "G" => CategoryTheory.Functor.op (Res) ⋙ (DQ)
local notation "F" => (DP) ⋙ (CR)
local notation "ℋ" => algebra D hD hDfin P hP

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private def dualCompletedRestrictionIsoApp (X : (Representations.{u} P)ᵒᵖ) :
    (G).obj X ≅ (F).obj X := by
  let E : ((G).obj X).V ≃ₗ[ℂ] ((F).obj X).V :=
    localDualCompletionEquiv D hD hDfin S hS hSfin r hP hQ X.unop hC hB
  refine isoOfLinearEquiv E
    ((action_intertwines_iff S hS hSfin hQ
      (X := (G).obj X) (Y := (F).obj X) E.toLinearMap).1 ?_)
  intro k t
  let Y := (DP).obj X
  have h := localDualCompletionEquiv_intertwines D hD hDfin S hS hSfin r hP hQ X.unop hC hB k t
  have h' := congrArg (fun A ↦ A k (E t))
    (completedRestriction_pairAction D hD hDfin S hS hSfin r hP hQ Y)
  exact h.trans h'.symm

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- Completed restriction of the larger rational contragredient is naturally
isomorphic to the rational contragredient of ordinary restriction. -/
def completedRestrictionDualIso : (F) ≅ (G) :=
  (NatIso.ofComponents (dualCompletedRestrictionIsoApp D hD hDfin S hS hSfin r hP hQ hC hB)
    (fun {X Y} f ↦ by
      let X₀ := X.unop
      let Y₀ := Y.unop
      let g : Y₀ ⟶ X₀ := f.unop
      let τ := restrictedDualPairMap hC hP g
      apply hom_ext
      apply LinearMap.ext
      intro t
      let t' := linearMap (restrictedDualPairMap hB hQ ((Res).map g)) t
      let E₀ := localDualCompletionEquiv D hD hDfin S hS hSfin r hP hQ X₀ hC hB
      let E₁ := localDualCompletionEquiv D hD hDfin S hS hSfin r hP hQ Y₀ hC hB
      change E₁ t' = linearMap ((CR).map τ) (E₀ t)
      apply Subtype.ext
      apply Subtype.ext
      apply LinearMap.ext
      intro k
      let α := restrictedDualEvaluation ((Res).obj X₀).coaction hB t
      let β := restrictedDualEvaluation ((Res).obj Y₀).coaction hB t'
      let E := pairDualHeckeCompletionEquiv D hD hDfin hP Y₀ hC
      have hab : β = α.comp (linearMap (P := P) g) := by
        apply LinearMap.ext
        intro v
        change β v = α (linearMap ((Res).map g) v)
        exact restrictedDualPairMap_evaluation hB hQ ((Res).map g) t v
      have h₁ : (E₁ t').val.val k = (E β).val k :=
        localDualCompletionEquiv_apply D hD hDfin S hS hSfin r hP hQ Y₀ hC hB t' k
      have h₂ := pairDualHeckeCompletionEquiv_natural D hD hDfin hP hC g α k
      have h₃ := completedRestrictionFunctor_map_apply D hD hDfin S hS hSfin r hP hQ τ (E₀ t) k
      exact h₁.trans ((congrArg (fun w ↦ (E w).val k) hab).trans (h₂.trans h₃.symm)))).symm

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- On compact Hecke elements, the inverse completed restriction comparison
is evaluated by the ordinary compact dual action. -/
theorem completedRestrictionDualIso_inv_compactEvaluation (X : Representations.{u} P)
    (t : ((G).obj (Opposite.op X)).V) (f : CompactHecke.algebra D) :
    restrictedDualEvaluation X.coaction hC
      (((linearMap ((completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB).inv.app
        (Opposite.op X)) t).val).val (compactInclusion D hD hDfin P hP f)) =
    CompactHecke.fullDualAction X.coaction (f : WithConv (C →ₗ[ℂ] ℂ))
      (restrictedDualEvaluation ((Res).obj X).coaction hB t) := by
  let E := pairDualHeckeCompletionEquiv D hD hDfin hP X hC
  let φ := restrictedDualEvaluation ((Res).obj X).coaction hB t
  change restrictedDualEvaluation X.coaction hC
    ((E φ).val (compactInclusion D hD hDfin P hP f)) = _
  exact pairDualHeckeCompletionEquiv_evaluation D hD hDfin hP X hC φ f

section HermitianEvaluation

variable (γP : PairConjugation P) (γQ : PairConjugation Q)
  (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))

local notation "CP" => conjugateFunctor γP hC
local notation "η" => hermitianRestrictionComparison r hP hQ γP hC γQ hB hLie hCoord
  (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the Hermitian comparison on a compact Hecke element uses only
the compact coaction of the conjugate module. -/
theorem completedHermitianRestriction_inv_compactEvaluation (X : Representations.{u} P)
    (t : (restrictedHermitianDual ((Res).obj X) γQ hB hQ).V)
    (f : CompactHecke.algebra D) (v : X.V) :
    restrictedHermitianEvaluation X γP hC hP
      (((linearMap ((η).inv.app (Opposite.op X)) t).val).val
        (compactInclusion D hD hDfin P hP f)) v =
    restrictedHermitianEvaluation ((Res).obj X) γQ hB hQ t
      ((ConjugateSpace.of X.V).symm
        (LinearMap.tensorComponent (CompactHecke.convolutionAntipode
          (f : WithConv (C →ₗ[ℂ] ℂ))).ofConv
          (((CP).obj X).coact (ConjugateSpace.of X.V v)))) := by
  let Y := (CP).obj X
  let c := (conjugateCompactRestrictionIso r γP hC γQ hB hLie hCoord).hom.app X
  let t' := linearMap ((DQ).map c.op) t
  let w := ConjugateSpace.of X.V v
  let y := LinearMap.tensorComponent (CompactHecke.convolutionAntipode
    (f : WithConv (C →ₗ[ℂ] ℂ))).ofConv (Y.coact w)
  let k := compactInclusion D hD hDfin P hP f
  let η₀ := completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB
  let ψ := (η₀).inv.app (Opposite.op Y)
  let ev := restrictedDualEvaluation Y.coaction hC
  have hη := hermitianRestrictionComparison_inv_app r hP hQ γP hC γQ hB hLie hCoord η₀ X
  have h₀ : ev (((linearMap ((η).inv.app (Opposite.op X)) t).val).val k) w =
      ev (((linearMap ψ t').val).val k) w :=
    congrArg (fun m ↦ ev (((linearMap m t).val).val k) w) hη
  have h₁ : ev (((linearMap ψ t').val).val k) w =
      restrictedDualEvaluation ((Res).obj Y).coaction hB t' y :=
    LinearMap.congr_fun
      (completedRestrictionDualIso_inv_compactEvaluation D hD hDfin S hS hSfin r hP hQ hC hB Y t' f) w
  have h₂ := restrictedDualPairMap_evaluation hB hQ c t y
  have h₃ : linearMap c y = (ConjugateSpace.of X.V) ((ConjugateSpace.of X.V).symm y) :=
    (LinearEquiv.apply_symm_apply (ConjugateSpace.of X.V) y).symm
  exact h₀.trans (h₁.trans (h₂.trans (congrArg (restrictedDualEvaluation _ hB t) h₃)))

end HermitianEvaluation

section Hermitian

variable (γP : PairConjugation P) (γQ : PairConjugation Q)
  (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))
  (lP : WithConv (C →ₗ[ℂ] ℂ)) (hlP : CompactHecke.IsLeftIntegral lP) (h₁P : lP (1 : C) = 1)
  (lQ : WithConv (B →ₗ[ℂ] ℂ)) (hlQ : CompactHecke.IsLeftIntegral lQ) (h₁Q : lQ (1 : B) = 1)
  [EnoughProjectives (Representations.{u} Q)]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "Γ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap
local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ

set_option maxHeartbeats 1850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Algebraic Hermitian duality exchanges left derived Bernstein induction
with right derived Zuckerman induction in the same degree. -/
def bernsteinDerivedHermitianDualIso (X : Representations.{u} Q) (J : ProjectiveResolution X) (n : ℕ) :
    (HP).obj (Opposite.op (((LInd) n).obj X)) ≅ ((Γ) n).obj ((HQ).obj (Opposite.op X)) :=
  derivedHermitianComparison_of_natIso D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
    lP hlP h₁P lQ hlQ h₁Q
    (hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord
      (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
      (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)) X J n

end Hermitian

end ClassicalFPP.PairHecke
