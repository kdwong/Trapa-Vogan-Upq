import ClassicalFPP.PairHermitianDualFunctor
import ClassicalFPP.PairRestrictedDualRestriction

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))

local notation "Res" => restrictCompactFunctor r
local notation "CP" => conjugateFunctor γP hC
local notation "CQ" => conjugateFunctor γQ hB
local notation "coord" => r.coordinate.toAlgHom

include hCoord in
private theorem conjugate_pullPoint (p : B →ₐ[ℂ] ℂ) :
    (γP.coordinate.point (toConv (p.comp coord))).ofConv =
      (γQ.coordinate.point (toConv p)).ofConv.comp coord := by
  ext c
  change star (p (r.coordinate (γP.coordinate.equiv c))) =
    star (p (γQ.coordinate.equiv (r.coordinate c)))
  rw [hCoord]

include hCoord in
private theorem restrictConjugate_point (X : Representations.{u} P)
    (p : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint p ((CP ⋙ Res).obj X).coaction (ConjugateSpace.of X.V v) =
      atPoint p ((Res ⋙ CQ).obj X).coaction (ConjugateSpace.of X.V v) := by
  let G := conjugateModule X γP hC
  let Y := restrictCompact r X
  let e := ConjugateSpace.of X.V
  let q : B →ₐ[ℂ] ℂ := (γQ.coordinate.point (toConv p)).ofConv
  change atPoint p (restrictCompact r G).coaction (e v) =
    atPoint p (conjugateModule Y γQ hB).coaction (e v)
  have h₁ := restrictCompact_atPoint r G p (e v)
  unfold G at h₁
  rw [conjugateModule_coaction] at h₁ ⊢
  have h₂ := conjugateCoaction_atPoint γP.coordinate X.coaction hC (toConv (p.comp coord)) v
  have hp : (γP.coordinate.point (toConv (p.comp coord))).ofConv = q.comp coord :=
    conjugate_pullPoint r γP γQ hCoord p
  have h₃ := congrArg (fun a : C →ₐ[ℂ] ℂ ↦ e (atPoint a X.coaction v)) hp
  have h₄ := congrArg e (restrictCompact_atPoint r X q v).symm
  have h₅ := (conjugateCoaction_atPoint γQ.coordinate Y.coaction hB (toConv p) v).symm
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

/-- The canonical identity on the conjugate vector space commutes with compact restriction. -/
def restrictConjugateIso (X : Representations.{u} P) :
    (CP ⋙ Res).obj X ≅ (Res ⋙ CQ).obj X := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ (ConjugateSpace X.V)) ⟨?_, ?_⟩
  · intro x w
    obtain ⟨v, rfl⟩ := (ConjugateSpace.of X.V).surjective w
    have hP := conjugateModule_action_apply γP hC X x v
    have hQ := conjugateModule_action_apply γQ hB (restrictCompact r X) x v
    change (conjugateModule X γP hC).action x (ConjugateSpace.of X.V v) =
      (conjugateModule (restrictCompact r X) γQ hB).action x (ConjugateSpace.of X.V v)
    exact hP.trans ((congrArg (fun y ↦ ConjugateSpace.of X.V (X.action y v)) (hLie x)).trans hQ.symm)
  · symm
    apply colinear_of_algebraicPoints hB
    intro p w
    obtain ⟨v, rfl⟩ := (ConjugateSpace.of X.V).surjective w
    exact restrictConjugate_point r γP hC γQ hB hCoord X p v

/-- Conjugation commutes naturally with compact restriction for compatible real forms. -/
def conjugateCompactRestrictionIso : CP ⋙ Res ≅ Res ⋙ CQ :=
  NatIso.ofComponents (restrictConjugateIso r γP hC γQ hB hLie hCoord) (by
    intro X Y f
    apply hom_ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := (ConjugateSpace.of X.V).surjective w
    exact (conjugatePairMap_apply γP hC f v).trans
      (conjugatePairMap_apply γQ hB ((Res).map f) v).symm)

end ClassicalFPP.Representations
