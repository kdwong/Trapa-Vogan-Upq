import ClassicalFPP.LieInductionExact
import ClassicalFPP.PairRestrictedDualRestriction

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

open Representations

set_option allowUnsafeReducibility true in
attribute [local reducible] Langlands.HarishChandra.ofActions

universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates C H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
  (dp : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C D) x = ⁅P.inclusion D, x⁆)
  (dq : letI := Q.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅Q.inclusion D, x⁆)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "I" => lieInductionFunctor H P P₀ hP hp ip dp
local notation "I₀" => lieInductionFunctor H Q Q₀ hQ hq iq dq
local notation "R" => restrictCompactFunctor r
local notation "R₀" => restrictCompactFunctor s

private theorem envelopingCompact_atPoint (p : B →ₐ[ℂ] ℂ) (a : U) :
    atPoint p (EnvelopingCoaction.comodule Q.adjoint hQ) a =
      atPoint (p.comp r.coordinate.toAlgHom) (EnvelopingCoaction.comodule P.adjoint hP) a := by
  change LinearMap.tensorComponent p.toLinearMap (EnvelopingCoaction.algebraMap Q.adjoint hQ a) =
    LinearMap.tensorComponent (p.comp r.coordinate.toAlgHom).toLinearMap
      (EnvelopingCoaction.algebraMap P.adjoint hP a)
  rw [r.enveloping_adjoint hP hQ a]
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap _) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

set_option maxHeartbeats 450000 in
private theorem induction_atPoint (Z : Representations.{u} P₀)
    (p : C →ₐ[ℂ] ℂ) (a : U) (v : Z.V) :
    let π := (compactLieInductionRelations H Z.action).mkQ.restrictScalars ℂ
    atPoint p ((I).obj Z).coaction (π (a ⊗ₜ[ℂ] v)) =
      π (atPoint p (EnvelopingCoaction.comodule P.adjoint hP) a ⊗ₜ[ℂ] atPoint p Z.coaction v) := by
  intro π
  let c := EnvelopingCoaction.comodule P.adjoint hP
  let _ := c
  let _ := Z.coaction
  let _ := tensor ℂ C U Z.V
  let _ := pairCoaction H P P₀ Z hP hp
  let q := quotientHom H Z.action P.adjoint hP P₀.adjoint Z.coaction hp (inducing_covariance H P₀ Z)
  have h := atPoint_natural p q.toLinearMap q.map_coact (a ⊗ₜ[ℂ] v)
  have hc : ((I).obj Z).coaction = pairCoaction H P P₀ Z hP hp :=
    pairModule_coaction H P P₀ Z hP hp ip dp
  rw [hc]
  exact h.trans (congrArg π (atPoint_tensor p c Z.coaction a v))

section ChangeAction

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
  {σ τ : H →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Equality of the inducing actions identifies the two balanced quotients. -/
private def changeAction (e : σ = τ) :
    compactLieInducedModule H σ ≃ₗ[ℂ] compactLieInducedModule H τ := by
  cases e
  exact LinearEquiv.refl ℂ _

private theorem changeAction_mk (e : σ = τ) (w : U ⊗[ℂ] V) :
    changeAction H e ((compactLieInductionRelations H σ).mkQ w) =
      (compactLieInductionRelations H τ).mkQ w := by
  cases e
  rfl

private theorem changeAction_lie (e : σ = τ) (x : g) (w : compactLieInducedModule H σ) :
    changeAction H e (RationalInduction.action H σ x w) =
      RationalInduction.action H τ x (changeAction H e w) := by
  cases e
  rfl

end ChangeAction

private theorem restriction_action (Z : Representations.{u} P₀) :
    Z.action = (restrictCompact s Z).action := rfl

local notation "T" => fun Z ↦ changeAction H (restriction_action H s Z)

include hrs in
private theorem induction_restriction_atPoint (Z : Representations.{u} P₀)
    (p : B →ₐ[ℂ] ℂ) (x : ((I).obj Z).V) :
    T Z (atPoint p (restrictCompact r ((I).obj Z)).coaction x) =
      atPoint p ((I₀).obj (restrictCompact s Z)).coaction (T Z x) := by
  let Z₀ := restrictCompact s Z
  let e := p.comp r.coordinate.toAlgHom
  let π := (compactLieInductionRelations H Z.action).mkQ.restrictScalars ℂ
  let π₀ := (compactLieInductionRelations H Z₀.action).mkQ.restrictScalars ℂ
  have hv (v : Z.V) : atPoint p Z₀.coaction v = atPoint e Z.coaction v :=
    (restrictCompact_atPoint s Z p v).trans
      (congrArg (fun q : C →ₐ[ℂ] ℂ ↦ atPoint q Z.coaction v)
        (congrArg (fun c ↦ p.comp c) hrs.symm))
  have hπ (w : U ⊗[ℂ] Z.V) : T Z (π w) = π₀ w := changeAction_mk H _ w
  have h : (T Z).toLinearMap.comp ((atPoint e ((I).obj Z).coaction).comp π) =
      (atPoint p ((I₀).obj Z₀).coaction).comp π₀ := by
    apply TensorProduct.ext'
    intro a v
    have h₁ := induction_atPoint H hP hp ip dp Z e a v
    have h₂ := induction_atPoint H hQ hq iq dq Z₀ p a v
    have hT := congrArg₂ (fun (q : U) (z : Z.V) ↦ q ⊗ₜ[ℂ] z)
      (envelopingCompact_atPoint r hP hQ p a) (hv v)
    exact (congrArg (T Z) h₁).trans ((hπ _).trans ((congrArg π₀ hT.symm).trans h₂.symm))
  refine (congrArg (T Z) (restrictCompact_atPoint r ((I).obj Z) p x)).trans ?_
  obtain ⟨w, hw⟩ := (compactLieInductionRelations H Z.action).mkQ_surjective x
  have hx : π₀ w = T Z x := (hπ w).symm.trans (congrArg (T Z) hw)
  exact (congrArg (fun v ↦ T Z (atPoint e ((I).obj Z).coaction v)) hw.symm).trans
    ((LinearMap.congr_fun h w).trans (congrArg (atPoint p ((I₀).obj Z₀).coaction) hx))

private def inductionCompactRestrictionIsoApp (Z : Representations.{u} P₀) :
    (I ⋙ R).obj Z ≅ (R₀ ⋙ I₀).obj Z := by
  let X := restrictCompact r ((I).obj Z)
  let Y := (I₀).obj (restrictCompact s Z)
  refine isoOfLinearEquiv (X := X) (Y := Y) (T Z) ⟨?_, ?_⟩
  · intro x w
    exact changeAction_lie H (restriction_action H s Z) x w
  · exact (colinear_of_algebraicPoints hB (c := X.coaction) (d := Y.coaction)
      (T Z).toLinearMap
      (induction_restriction_atPoint H r s hrs hP hQ hp hq ip iq dp dq Z)).symm

local notation "E" => inductionCompactRestrictionIsoApp H r s hrs hB hP hQ hp hq ip iq dp dq

private theorem restrictionIso_generator (Z : Representations.{u} P₀) (v : Z.V) :
    linearMap (E Z).hom (compactLieInducedGenerator H Z.action v) =
      compactLieInducedGenerator H ((R₀).obj Z).action v :=
  changeAction_mk H (restriction_action H s Z) ((1 : U) ⊗ₜ[ℂ] v)

private theorem restrictionIso_inv_generator (Z : Representations.{u} P₀) (v : Z.V) :
    linearMap (E Z).inv (compactLieInducedGenerator H ((R₀).obj Z).action v) =
      compactLieInducedGenerator H Z.action v := by
  have e := restrictionIso_generator H r s hrs hB hP hQ hp hq ip iq dp dq Z v
  refine (congrArg (linearMap (E Z).inv) e.symm).trans ?_
  exact LinearMap.congr_fun (congrArg linearMap (E Z).hom_inv_id) _

/-- Enveloping induction at fixed group commutes with compact restriction. -/
def lieInductionCompactRestrictionIso : I ⋙ R ≅ R₀ ⋙ I₀ := by
  refine NatIso.ofComponents E ?_
  intro X Y f
  apply (cancel_epi (E X).inv).mp
  rw [← Category.assoc (E X).inv (E X).hom, Iso.inv_hom_id, Category.id_comp]
  apply pairInduced_hom_ext H Q Q₀ ((R₀).obj X) hQ hq iq dq ((R₀ ⋙ I₀).obj Y)
  intro x
  have e := restrictionIso_inv_generator H r s hrs hB hP hQ hp hq ip iq dp dq X x
  refine (congrArg (fun z ↦ linearMap (E Y).hom (linearMap ((I).map f) z)) e).trans ?_
  refine (congrArg (linearMap (E Y).hom)
    (lieInduction_map_generator H P P₀ hP hp ip dp f x)).trans ?_
  exact (restrictionIso_generator H r s hrs hB hP hQ hp hq ip iq dp dq Y (linearMap f x)).trans
    (lieInduction_map_generator H Q Q₀ hQ hq iq dq ((R₀).map f) x).symm

/-- The inverse comparison is the identity on inducing vectors. -/
theorem lieInductionCompactRestrictionIso_inv_generator (Z : Representations.{u} P₀)
    (v : Z.V) :
    linearMap ((lieInductionCompactRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq).inv.app Z)
        (compactLieInducedGenerator H ((R₀).obj Z).action v) =
      compactLieInducedGenerator H Z.action v :=
  restrictionIso_inv_generator H r s hrs hB hP hQ hp hq ip iq dp dq Z v

end ClassicalFPP.RationalInduction
