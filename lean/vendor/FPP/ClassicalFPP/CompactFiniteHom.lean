import ClassicalFPP.CompactZuckermanComputation
import ClassicalFPP.AdjointPairAction
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.CompactInjectives

noncomputable section

open CategoryTheory

namespace ClassicalFPP.Representations

universe u

variable {A g : Type u} [CommRing A] [Bialgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  (h : Function.Surjective P.inclusion) {X Y : Representations.{u} P}

private abbrev CompactSubmodule (X : Representations.{u} P) :=
  letI := X.coaction
  TauCeti.Subcomodule ℂ A X.V

private def compactStable (S : CompactSubmodule X) : X.StableSubmodule := by
  letI := X.coaction
  refine ⟨S, ?_⟩
  intro Z v hv
  obtain ⟨D, rfl⟩ := h Z
  let w : S := ⟨v, hv⟩
  have hd := RationalComodule.differential_natural D S.subtype w
  change TauCeti.Comodule.coactComponent (tangentFunctional A D) v =
    (S.subtype (TauCeti.Comodule.coactComponent (tangentFunctional A D) w) : X.V) at hd
  rw [LinearMap.congr_fun (X.differential D) v, hd]
  exact (TauCeti.Comodule.coactComponent (tangentFunctional A D) w).property

/-- A rational subcomodule is stable under a full compact Lie algebra. -/
abbrev stableSubmoduleOfFullCompact
    (S : let _ := X.coaction; TauCeti.Subcomodule ℂ A X.V) : X.StableSubmodule :=
  compactStable h S

private abbrev compactModule (S : CompactSubmodule X) : Representations.{u} P :=
  (compactStable h S).asGK

private def compactInclusion (S : CompactSubmodule X) : compactModule h S ⟶ X :=
  ofMap (compactStable h S).inclusion (compactStable h S).inclusion_intertwines

private def compactInclusionOfLE {S U : CompactSubmodule X} (hSU : S ≤ U) :
    compactModule h S ⟶ compactModule h U := by
  letI := X.coaction
  let i := S.subtype.codRestrict U (fun v ↦ hSU v.property)
  refine ofMap i.toLinearMap (intertwines_of_full_compact h _ ?_)
  unfold coact compactModule
  rw [StableSubmodule.coaction_asGK, StableSubmodule.coaction_asGK]
  exact i.map_coact

private theorem compactInclusionOfLE_comp {S U : CompactSubmodule X} (hSU : S ≤ U) :
    compactInclusionOfLE h hSU ≫ compactInclusion h U = compactInclusion h S :=
  hom_ext rfl

private theorem exists_finite_submodule (X : Representations.{u} P) (v : X.V) :
    letI := X.coaction
    ∃ S : CompactSubmodule X, FiniteDimensional ℂ S.toSubmodule ∧ v ∈ S := by
  let _ := X.coaction
  exact TauCeti.Subcomodule.exists_finite_subcomodule_mem v

section FiniteTargets

variable {C k : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing k] [LieAlgebra ℂ k]
  {K : GKCoordinates C k} [K.Presentation] (hK : Function.Surjective K.inclusion)
  (hC : RationalComodule.AlgebraicPointsSeparate C)
  (l : WithConv (C →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : C) = 1)
  {V W : Representations.{u} K}

include hK hC l hl h₁ in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Morphisms at the full compact Lie algebra are determined by
postcomposition with morphisms into finite-dimensional modules. -/
theorem hom_eq_of_finite_postcomp (f g : V ⟶ W)
    (hfg : ∀ (T : Representations.{u} K) [FiniteDimensional ℂ T.V] (p : W ⟶ T), f ≫ p = g ≫ p) :
    f = g := by
  apply hom_ext
  apply LinearMap.ext
  intro v
  let z := linearMap f v - linearMap g v
  let _ := W.coaction
  obtain ⟨S, hS, hz⟩ := exists_finite_submodule W z
  let T := compactModule hK S
  let _ : FiniteDimensional ℂ T.V := hS
  let i : T ⟶ W := compactInclusion hK S
  let _ : Mono i := mono_of_injective i Subtype.val_injective
  let _ : Injective T := injective_of_full_compact hK hC l hl h₁ T
  let p := Injective.factorThru (𝟙 T) i
  have hm := congrArg (fun m : V ⟶ T ↦ linearMap m v) (hfg T p)
  change linearMap p (linearMap f v) = linearMap p (linearMap g v) at hm
  have hz₀ : linearMap p z = 0 := (map_sub (linearMap p) _ _).trans (sub_eq_zero.mpr hm)
  let w : T.V := ⟨z, hz⟩
  have hp := congrArg (fun m : T ⟶ T ↦ linearMap m w) (Injective.comp_factorThru (𝟙 T) i)
  change linearMap p z = w at hp
  exact sub_eq_zero.mp (congrArg Subtype.val (hp.symm.trans hz₀))

end FiniteTargets

variable (e : (T : Representations.{u} P) → [FiniteDimensional ℂ T.V] → (T ⟶ X) → (T ⟶ Y))
  (he : ∀ {T U : Representations.{u} P} [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]
    (a : T ⟶ U) (f : U ⟶ X), e T (a ≫ f) = a ≫ e U f)

include h he in
private theorem exists_pairMap_of_finiteHom :
    ∃ F : X ⟶ Y, ∀ (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (f : T ⟶ X),
      f ≫ F = e T f := by
  let _ := X.coaction
  let _ := Y.coaction
  let ev (S : CompactSubmodule X) [FiniteDimensional ℂ S.toSubmodule] :
      compactModule h S ⟶ Y :=
    let _ : FiniteDimensional ℂ (compactModule h S).V := ‹FiniteDimensional ℂ S.toSubmodule›
    e (compactModule h S) (compactInclusion h S)
  have ht {S U : CompactSubmodule X} [FiniteDimensional ℂ S.toSubmodule]
      [FiniteDimensional ℂ U.toSubmodule] (hSU : S ≤ U) :
      ev S = compactInclusionOfLE h hSU ≫ ev U := by
    let _ : FiniteDimensional ℂ (compactModule h S).V := ‹FiniteDimensional ℂ S.toSubmodule›
    let _ : FiniteDimensional ℂ (compactModule h U).V := ‹FiniteDimensional ℂ U.toSubmodule›
    simpa only [compactInclusionOfLE_comp] using
      he (compactInclusionOfLE h hSU) (compactInclusion h U)
  have hs {S U : CompactSubmodule X} [FiniteDimensional ℂ S.toSubmodule]
      [FiniteDimensional ℂ U.toSubmodule] (v : X.V) (hv : v ∈ S) (hv' : v ∈ U) :
      linearMap (ev S) ⟨v, hv⟩ = linearMap (ev U) ⟨v, hv'⟩ := by
    let _ : FiniteDimensional ℂ (S ⊔ U).toSubmodule := by
      exact Submodule.finite_sup S.toSubmodule U.toSubmodule
    have hS : S ≤ S ⊔ U := le_sup_left
    have hU : U ≤ S ⊔ U := le_sup_right
    exact (congrArg (fun f : compactModule h S ⟶ Y ↦ linearMap f (⟨v, hv⟩ : S))
        (ht hS)).trans
      (congrArg (fun f : compactModule h U ⟶ Y ↦ linearMap f (⟨v, hv'⟩ : U))
        (ht hU)).symm
  choose S hS hv using exists_finite_submodule X
  let G (v : X.V) : Y.V :=
    let _ := hS v
    linearMap (ev (S v)) ⟨v, hv v⟩
  have hG (U : CompactSubmodule X) [FiniteDimensional ℂ U.toSubmodule] (v : U) :
      G v = linearMap (ev U) v := by
    let _ := hS (v : X.V)
    exact hs v (hv v) v.property
  let F : X.V →ₗ[ℂ] Y.V :=
    { toFun := G
      map_add' := fun v w ↦ by
        let U := S v ⊔ S w
        let _ := hS v
        let _ := hS w
        let _ : FiniteDimensional ℂ U.toSubmodule := by
          exact Submodule.finite_sup (S v).toSubmodule (S w).toSubmodule
        have hvU : S v ≤ U := le_sup_left
        have hwU : S w ≤ U := le_sup_right
        let v' : U := ⟨v, hvU (hv v)⟩
        let w' : U := ⟨w, hwU (hv w)⟩
        exact (hG U (v' + w')).trans ((map_add (linearMap (ev U)) v' w').trans
          (congrArg₂ (· + ·) (hG U v') (hG U w')).symm)
      map_smul' := fun c v ↦ by
        let _ := hS v
        let v' : S v := ⟨v, hv v⟩
        exact (hG (S v) (c • v')).trans ((map_smul (linearMap (ev (S v))) c v').trans
          (congrArg (c • ·) (hG (S v) v')).symm) }
  have hF (U : CompactSubmodule X) [FiniteDimensional ℂ U.toSubmodule] :
      F ∘ₗ U.subtype.toLinearMap = linearMap (ev U) := LinearMap.ext (hG U)
  have hcoact : F.rTensor A ∘ₗ X.coact = Y.coact ∘ₗ F := by
    ext v
    let _ := hS v
    let U := S v
    let u : (compactModule h U).V := (⟨v, hv v⟩ : U)
    let j : (compactModule h U).V →ₗ[ℂ] X.V := U.subtype.toLinearMap
    change F.rTensor A (X.coact (j u)) = Y.coact (F (j u))
    have hU : j.rTensor A ((compactModule h U).coact u) = X.coact (j u) :=
      (LinearMap.congr_fun (morphism_intertwines (compactInclusion h U)).2 u).symm
    have hu : F (j u) = linearMap (ev U) u := hG U u
    have hj : F ∘ₗ j = linearMap (ev U) := hF U
    rw [← hU, ← LinearMap.rTensor_comp_apply, hj, hu]
    exact (LinearMap.congr_fun (morphism_intertwines (ev U)).2 u).symm
  refine ⟨ofMap F (intertwines_of_full_compact h _ hcoact), ?_⟩
  intro T _ f
  let _ := T.coaction
  let a := toComoduleHom (morphism_intertwines f)
  let U := a.range
  let _ : FiniteDimensional ℂ U.toSubmodule := a.range_finite
  let b := a.codRestrict U a.mem_range_self
  let i : T ⟶ compactModule h U := ofMap b.toLinearMap
    (intertwines_of_full_compact h _ (by
      unfold coact compactModule
      rw [StableSubmodule.coaction_asGK]
      exact b.map_coact))
  have hi : i ≫ compactInclusion h U = f := hom_ext rfl
  have hj : compactInclusion h U ≫ ofMap F (intertwines_of_full_compact h _ hcoact) =
      ev U := hom_ext (hF U)
  rw [← hi, Category.assoc, hj]
  let _ : FiniteDimensional ℂ (compactModule h U).V := a.range_finite
  exact (he i (compactInclusion h U)).symm

include h in
/-- Two compact-module morphisms agree when their composites with all maps from
finite-dimensional modules agree. -/
theorem hom_ext_of_finiteCompactTypes {F G : X ⟶ Y}
    (hFG : ∀ (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (f : T ⟶ X),
      f ≫ F = f ≫ G) : F = G := by
  apply hom_ext
  ext v
  obtain ⟨S, hS, hv⟩ := exists_finite_submodule X v
  let _ : FiniteDimensional ℂ (compactModule h S).V := hS
  exact congrArg (fun k : compactModule h S ⟶ Y ↦ linearMap k ⟨v, hv⟩)
    (hFG (compactModule h S) (compactInclusion h S))

include h in
/-- A compact module is zero if every morphism from a finite-dimensional
compact module is zero. -/
theorem isZero_of_finiteCompactHom
    (hzero : ∀ (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (f : T ⟶ X), f = 0) :
    CategoryTheory.Limits.IsZero X := by
  apply (CategoryTheory.Limits.IsZero.iff_id_eq_zero X).mpr
  apply hom_ext_of_finiteCompactTypes h
  intro T _ f
  simpa only [Category.comp_id, CategoryTheory.Limits.comp_zero] using hzero T f

include h in
/-- An isomorphism of Hom spaces, natural in all finite-dimensional compact
sources, is represented by an isomorphism of compact modules. -/
theorem exists_compactIso_of_finiteHomIso
    (E : (T : Representations.{u} P) → [FiniteDimensional ℂ T.V] → (T ⟶ X) ≃ₗ[ℂ] (T ⟶ Y))
    (hE : ∀ {T U : Representations.{u} P} [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]
      (a : T ⟶ U) (f : U ⟶ X), E T (a ≫ f) = a ≫ E U f) :
    ∃ I : X ≅ Y, ∀ (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (f : T ⟶ X),
      f ≫ I.hom = E T f := by
  obtain ⟨F, hF⟩ := exists_pairMap_of_finiteHom h (fun T _ ↦ E T) hE
  have hInv {T U : Representations.{u} P} [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]
      (a : T ⟶ U) (f : U ⟶ Y) : (E T).symm (a ≫ f) = a ≫ (E U).symm f := by
    apply (E T).injective
    rw [hE, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨G, hG⟩ := exists_pairMap_of_finiteHom h (fun T _ ↦ (E T).symm) hInv
  have h₁ : F ≫ G = 𝟙 X := by
    apply hom_ext_of_finiteCompactTypes h
    intro T _ f
    rw [← Category.assoc, hF, hG, LinearEquiv.symm_apply_apply, Category.comp_id]
  have h₂ : G ≫ F = 𝟙 Y := by
    apply hom_ext_of_finiteCompactTypes h
    intro T _ f
    rw [← Category.assoc, hG, hF, LinearEquiv.apply_symm_apply, Category.comp_id]
  exact ⟨⟨F, G, h₁, h₂⟩, hF⟩

section AmbientAction

open TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

variable {B k g₀ : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing k] [LieAlgebra ℂ k] [LieRing g₀] [LieAlgebra ℂ g₀]
  {Pk : GKCoordinates B k} [Pk.Presentation] {P₀ : GKCoordinates B g₀} [P₀.Presentation]
  (hfull : Function.Surjective Pk.inclusion)
  (j : k →ₗ⁅ℂ⁆ g₀) (hj : j.comp Pk.inclusion = P₀.inclusion)
  (ha : (j.toLinearMap.rTensor B).comp Pk.adjoint.coact = P₀.adjoint.coact.comp j.toLinearMap)
  (h₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)
  (hder : letI := P₀.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g₀),
      coactComponent (tangentFunctional B d) x = ⁅P₀.inclusion d, x⁆)
  (hA : RationalComodule.AlgebraicPointsSeparate B)

local notation "Res" => restrictLieFunctor j hj ha
local notation "U" => adjointModule P₀ h₀ hder
local notation "F" => tensorRight (Functor.obj (Res) (U)) hA

/-- Precompose the ambient Lie action with a map from a compact module,
viewing the ambient adjoint representation as a compact module. -/
def compactHom_adjointAction {T : Representations.{u} Pk} {Z : Representations.{u} P₀}
    (f : T ⟶ (Res).obj Z) : (F).obj T ⟶ (Res).obj Z := by
  let μ := adjointAction P₀ h₀ hder hA Z
  let L : ((F).obj ((Res).obj Z)).V →ₗ[ℂ] ((Res).obj Z).V := linearMap (P := P₀) μ
  let μ₀ : (F).obj ((Res).obj Z) ⟶ (Res).obj Z :=
    ofMap L (intertwines_of_full_compact hfull L (by
      have h := (morphism_intertwines (P := P₀) μ).2.symm
      rw [restrictLieFunctor_coact]
      change L.rTensor B ∘ₗ (tensorProduct ((Res).obj Z) ((Res).obj (U)) hA).coact = Z.coact ∘ₗ L
      change L.rTensor B ∘ₗ (tensorProduct Z (U) hA).coact = Z.coact ∘ₗ L at h
      unfold coact at h ⊢
      rw [tensorProduct_coaction] at h ⊢
      rw [show ((Res).obj Z).coaction = Z.coaction from inflate_coaction j hj ha Z,
        show ((Res).obj (U)).coaction = (U).coaction from inflate_coaction j hj ha (U)]
      exact h))
  exact (F).map f ≫ μ₀

@[simp] theorem compactHom_adjointAction_apply {T : Representations.{u} Pk} {Z : Representations.{u} P₀}
    (f : T ⟶ (Res).obj Z) (v : T.V) (x : g₀) :
    linearMap (compactHom_adjointAction hfull j hj ha h₀ hder hA f) (v ⊗ₜ[ℂ] x) =
      Z.action x (linearMap f v) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A compact-module comparison lifts to the full pair when it commutes with
evaluation of the adjoint action on every finite-dimensional compact source. -/
theorem exists_ambientIso_of_compactHom_adjointAction {Z W : Representations.{u} P₀}
    (e : (Res).obj Z ≅ (Res).obj W)
    (he : ∀ (T : Representations.{u} Pk) [FiniteDimensional ℂ T.V] (f : T ⟶ (Res).obj Z),
      compactHom_adjointAction hfull j hj ha h₀ hder hA f ≫ e.hom =
        compactHom_adjointAction hfull j hj ha h₀ hder hA (f ≫ e.hom)) :
    ∃ E : Z ≅ W, (Res).map E.hom = e.hom := by
  let E : Z.V ≃ₗ[ℂ] W.V := ((forgetLinear (P := Pk)).mapIso e).toLinearEquiv
  have h := (morphism_intertwines e.hom).2
  rw [restrictLieFunctor_coact, restrictLieFunctor_coact] at h
  refine ⟨isoOfLinearEquiv E ⟨?_, h⟩, hom_ext rfl⟩
  intro x v
  obtain ⟨S, hS, hv⟩ := exists_finite_submodule ((Res).obj Z) v
  let T := compactModule hfull S
  let _ : FiniteDimensional ℂ T.V := hS
  let w : T.V := (⟨v, hv⟩ : S)
  let f : T ⟶ (Res).obj Z := compactInclusion hfull S
  have htest := congrArg (fun a : (F).obj T ⟶ (Res).obj W ↦ linearMap a (w ⊗ₜ[ℂ] x)) (he T f)
  simp only [linearMap_comp, LinearMap.comp_apply] at htest
  exact htest

end AmbientAction

end ClassicalFPP.Representations
