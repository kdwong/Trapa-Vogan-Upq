import ClassicalFPP.BernsteinLieComparison
import ClassicalFPP.BernsteinTensorGenerator
import ClassicalFPP.LeftDerivedCoherence
import ClassicalFPP.ZuckermanLieRestrictionTensor
import ClassicalFPP.BernsteinTensorCurried
import ClassicalFPP.BernsteinTensorNaturality

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

/-- Pasting the tensor square with the two coefficient identifications. -/
private theorem pasteTensorComparison {𝒜 : Type*} [Category 𝒜]
    {A B C D E F G H I J K L : 𝒜}
    {u : A ⟶ B} {v : B ⟶ C} {a : C ⟶ D} {b : B ⟶ E} {c : E ⟶ D} {k : D ⟶ F}
    {k₁ : E ⟶ G} {d₃ : G ⟶ H} {d₂ : H ⟶ F}
    {e : A ⟶ I} {t : I ⟶ J} {w : J ⟶ G}
    {f : I ⟶ K} {m : K ⟶ L} {n : J ⟶ L} {z : L ⟶ H}
    (hL : v ≫ a = b ≫ c) (hK : c ≫ k = k₁ ≫ d₃ ≫ d₂)
    (hRaw : u ≫ b ≫ k₁ = e ≫ t ≫ w) (hF : n ≫ z = w ≫ d₃)
    (hn : f ≫ m = t ≫ n) :
    (u ≫ v) ≫ a ≫ k = (e ≫ f) ≫ m ≫ z ≫ d₂ := by
  simp only [Category.assoc, reassoc_of% hL, hK, reassoc_of% hn, reassoc_of% hF]
  simpa only [Category.assoc] using congrArg (· ≫ d₃ ≫ d₂) hRaw

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (H : LieSubalgebra ℂ g) {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates C H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)
  (hQ₀ : EnvelopingCoaction.PreservesBracket Q₀.adjoint)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (hder : letI := P.adjoint
    ∀ (Y : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C Y) x = ⁅P.inclusion Y, x⁆)
  (hconj : ∀ (p : WithConv (C →ₐ[ℂ] ℂ)) (Y : AlgebraicGroupLieAlgebra ℂ C),
    atPoint p.ofConv P.adjoint (P.inclusion Y) = P.inclusion (conjugateTangent p Y))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
local notation "T₀" => restrictCompact r T
local notation "Tₖ" => Functor.obj (L) T
local notation "T₀ₖ" => restrictCompact s (Tₖ)
local notation "F" => tensorRight T hC
local notation "F₀" => tensorRight (T₀) hB
local notation "Fₖ" => tensorRight (Tₖ) hC
local notation "F₀ₖ" => tensorRight (T₀ₖ) hB
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Indₖ" => bernsteinFunctor D hD hDfin S hS hSfin s hP₀ hQ₀
local notation "e" => restrictLieTensorIso H.incl ip hp hC T
local notation "θ" => bernsteinLieRestrictionIso D hD hDfin S hS hSfin H s hP hP₀ hQ₀
  hp hq ip iq hC hder hconj r hQ hrs
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T
local notation "pₖ" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin s hP₀ hQ₀ i₀ h₀ hC hB (Tₖ)
local notation "ξ" => CompactHecke.regularDensityEquiv D hD hDfin i₀ h₀
local notation "ρ" => compactTensorQuotient D hD hDfin P hP
local notation "ρₖ" => compactTensorQuotient D hD hDfin P₀ hP₀
local notation "RHecke" => CompactHecke.algebra D
local notation "M" => bernsteinTmul D hD hDfin S hS hSfin r hP hQ
local notation "Mₖ" => bernsteinTmul D hD hDfin S hS hSfin s hP₀ hQ₀

local instance blrAmbientFinite : FiniteDimensional ℂ (Tₖ).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance blrCoefficientFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance blrRestrictedCoefficientFinite : FiniteDimensional ℂ (T₀ₖ).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

/-- The tensor comparison for the inducing coefficient under restriction of its Lie action. -/
def bernsteinLieRestrictionCoefficientIso : (F₀) ⋙ (L₀) ≅ (L₀) ⋙ (F₀ₖ) :=
  restrictLieTensorIso H.incl iq hq hB (T₀) ≪≫
    Functor.isoWhiskerLeft (L₀) (tensorRightFactorIso hB
      (RationalInduction.restrictCompactLieIsoApp H r s hrs hp hq ip iq T).symm)

local notation "k" => bernsteinLieRestrictionCoefficientIso H r s hrs hp hq ip iq hB T

set_option backward.isDefEq.respectTransparency false in
private theorem lieRestrictionHom_generator
    (X : Representations.{u} Q) (f : RHecke) (x : X.V) :
    linearMap ((θ).hom.app X) ((M) X ((ρ) f) x) = (Mₖ) ((L₀).obj X) ((ρₖ) f) x := by
  let w := (Mₖ) ((L₀).obj X) ((ρₖ) f) x
  have h : linearMap ((θ).inv.app X) w = (M) X ((ρ) f) x :=
    bernsteinLieRestrictionIso_inv_compactGenerator D hD hDfin S hS hSfin H s hP hP₀ hQ₀
      hp hq ip iq X hC hder hconj r hQ hrs f x
  have hw : (θ).inv.app X ≫ (θ).hom.app X = 𝟙 _ := Iso.inv_hom_id_app (θ) X
  exact (congrArg (linearMap ((θ).hom.app X)) h.symm).trans
    (congrArg (fun a : (Indₖ).obj ((L₀).obj X) ⟶ (Indₖ).obj ((L₀).obj X) ↦ linearMap a w) hw)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- The Bernstein tensor projection commutes with restriction of the Lie algebra action. -/
theorem bernsteinLieRestrictionTensor_square (X : Representations.{u} Q) :
    (L).map ((p).hom.app X) ≫ (θ).hom.app ((F₀).obj X) ≫ (Indₖ).map ((k).hom.app X) =
      (e).hom.app ((Ind).obj X) ≫ (Fₖ).map ((θ).hom.app X) ≫ (pₖ).hom.app ((L₀).obj X) := by
  let Y := (F₀).obj X
  let Xₖ := (L₀).obj X
  let Z := (F₀ₖ).obj Xₖ
  let f₁ : (L).obj ((F).obj ((Ind).obj X)) ⟶ (Indₖ).obj Z :=
    (L).map ((p).hom.app X) ≫ (θ).hom.app Y ≫ (Indₖ).map ((k).hom.app X)
  let f₂ : (L).obj ((F).obj ((Ind).obj X)) ⟶ (Indₖ).obj Z :=
    (e).hom.app ((Ind).obj X) ≫ (Fₖ).map ((θ).hom.app X) ≫ (pₖ).hom.app Xₖ
  change f₁ = f₂
  apply hom_ext
  apply TensorProduct.ext'
  intro v t
  let G := bernsteinCompactGenerator D hD hDfin S hS hSfin r hP hQ X
  obtain ⟨w, rfl⟩ := bernsteinCompactGenerator_surjective D hD hDfin S hS hSfin r hP hQ X v
  have h : (linearMap f₁).comp (((TensorProduct.mk ℂ ((Ind).obj X).V T.V).flip t).comp G) =
      (linearMap f₂).comp (((TensorProduct.mk ℂ ((Ind).obj X).V T.V).flip t).comp G) := by
    apply TensorProduct.ext'
    intro f x
    let a := (ξ).symm f
    have hf : (ξ) a = f := (ξ).apply_symm_apply f
    let b := Module.finBasis ℂ T.V
    let bₖ : Module.Basis (Fin (Module.finrank ℂ T.V)) ℂ (Tₖ).V := b
    let c (j : Fin (Module.finrank ℂ T.V)) := by
      let _ := T.coaction
      exact (ξ) (a * matrixCoefficient (C := C) (b.coord j) t)
    have hpMain :
        linearMap ((p).hom.app X) ((M) X ((ρ) f) x ⊗ₜ[ℂ] t) =
          ∑ j, (M) Y ((ρ) (c j)) (x ⊗ₜ[ℂ] b j) := by
      have hb := bernsteinTensorProjection_compactGenerator D hD hDfin S hS hSfin r hP hQ
        i₀ h₀ hC hB T b X a x t
      change linearMap ((p).hom.app X) ((M) X ((ρ) ((ξ) a)) x ⊗ₜ[ℂ] t) = _ at hb
      exact (congrArg (fun l : RHecke ↦ linearMap ((p).hom.app X)
        ((M) X ((ρ) l) x ⊗ₜ[ℂ] t)) hf.symm).trans hb
    have hpCompact :
        linearMap ((pₖ).hom.app Xₖ) ((Mₖ) Xₖ ((ρₖ) f) x ⊗ₜ[ℂ] t) =
          ∑ j, (Mₖ) Z ((ρₖ) (c j)) (x ⊗ₜ[ℂ] b j) := by
      have hb := bernsteinTensorProjection_compactGenerator D hD hDfin S hS hSfin s hP₀ hQ₀
        i₀ h₀ hC hB (Tₖ) bₖ Xₖ a x t
      change linearMap ((pₖ).hom.app Xₖ) ((Mₖ) Xₖ ((ρₖ) ((ξ) a)) x ⊗ₜ[ℂ] t) = _ at hb
      refine (congrArg (fun l : RHecke ↦ linearMap ((pₖ).hom.app Xₖ)
        ((Mₖ) Xₖ ((ρₖ) l) x ⊗ₜ[ℂ] t)) hf.symm).trans (hb.trans ?_)
      refine Finset.sum_congr rfl ?_
      intro j _
      have hc := congrArg (fun d : TauCeti.Comodule ℂ C T.V ↦
        letI := d
        (ξ) (a * matrixCoefficient (C := C) (b.coord j) t))
        (restrictLieFunctor_coaction (P := P) (Q := P₀) H.incl ip hp T)
      exact congrArg (fun l : RHecke ↦ (Mₖ) Z ((ρₖ) l) (x ⊗ₜ[ℂ] b j)) hc
    let m := linearMap ((θ).hom.app Y ≫ (Indₖ).map ((k).hom.app X))
    have hm (l : RHecke) (j : Fin (Module.finrank ℂ T.V)) :
        m ((M) Y ((ρ) l) (x ⊗ₜ[ℂ] b j)) = (Mₖ) Z ((ρₖ) l) (x ⊗ₜ[ℂ] b j) := by
      have he := lieRestrictionHom_generator D hD hDfin S hS hSfin H r s hrs hP hQ hP₀ hQ₀
        hp hq ip iq hC hder hconj Y l (x ⊗ₜ[ℂ] b j)
      let q := (k).hom.app X
      exact (congrArg (linearMap ((Indₖ).map q)) he).trans
        (bernsteinMap_tmul D hD hDfin S hS hSfin s hP₀ hQ₀ ((L₀).obj Y) (linearMap q)
          (morphism_intertwines q) ((ρₖ) l) (x ⊗ₜ[ℂ] b j))
    have he := lieRestrictionHom_generator D hD hDfin S hS hSfin H r s hrs hP hQ hP₀ hQ₀
      hp hq ip iq hC hder hconj X f x
    change m (linearMap ((p).hom.app X) ((M) X ((ρ) f) x ⊗ₜ[ℂ] t)) =
      linearMap ((pₖ).hom.app Xₖ) (linearMap ((θ).hom.app X) ((M) X ((ρ) f) x) ⊗ₜ[ℂ] t)
    rw [hpMain, he, hpCompact, map_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ hm (c j) j)
  exact LinearMap.congr_fun h w

section Derived

variable [EnoughProjectives (Representations.{u} Q)] [EnoughProjectives (Representations.{u} Q₀)]

local instance blrCoefficientProjects : (F₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (T₀)

local instance blrRestrictedCoefficientProjects : (F₀ₖ).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (T₀ₖ)

local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "DIndₖ" => bernsteinDerived D hD hDfin S hS hSfin s hP₀ hQ₀
local notation "Θ" => bernsteinDerivedLieRestrictionIso D hD hDfin S hS hSfin H s hP hP₀ hQ₀
  hp hq ip iq hC hder hconj r hQ hrs

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Bernstein tensor projection in each derived degree commutes with Lie restriction. -/
theorem bernsteinDerivedLieRestrictionTensor_square
    [(restrictLieFunctor (P := P) (Q := P₀) H.incl ip hp).PreservesHomology]
    [(restrictLieFunctor (P := Q) (Q := Q₀) H.incl iq hq).PreservesHomology]
    [(restrictLieFunctor (P := Q) (Q := Q₀) H.incl iq hq).PreservesProjectiveObjects]
    (X : Representations.{u} Q)
    (P' : ProjectiveResolution X) (n : ℕ) :
    (L).map (bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hC hB T P' n).hom ≫ ((Θ) n).hom.app ((F₀).obj X) ≫
      ((DIndₖ) n).map ((k).hom.app X) =
    (e).hom.app (((DInd) n).obj X) ≫ (Fₖ).map (((Θ) n).hom.app X) ≫
      (bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin s hP₀ hQ₀
        i₀ h₀ hC hB (Tₖ) ((L₀).mapProjectiveResolution P') n).hom := by
  let P₁ := (F₀).mapProjectiveResolution P'
  let P₂ := (L₀).mapProjectiveResolution P'
  let p₁ := LeftDerived.projectionIsoObj (Ind) (F) (F₀) (p) n P'
  let p₂ := LeftDerived.projectionIsoObj (Ind) (L) (L₀) (θ) n P'
  let q₁ := LeftDerived.projectionIsoObj (Ind) (L) (L₀) (θ) n P₁
  let q₂ := LeftDerived.projectionIsoObj (Indₖ) (Fₖ) (F₀ₖ) (pₖ) n P₂
  have hθ₁ : ((Θ) n).hom.app ((F₀).obj X) = q₁.hom :=
    LeftDerived.projectionIso_hom_app_eq (Ind) (L) (L₀) (θ) n P₁
  have hθ₂ : ((Θ) n).hom.app X = p₂.hom :=
    LeftDerived.projectionIso_hom_app_eq (Ind) (L) (L₀) (θ) n P'
  have hc := LeftDerived.projectionIsoObj_square (p) (θ) (θ) (pₖ) (e).hom (k).hom
    (fun V ↦ by
      change (e).hom.app ((Ind).obj V) ≫
          (𝟙 _ ≫ (Fₖ).map ((θ).hom.app V) ≫ 𝟙 _ ≫ (pₖ).hom.app ((L₀).obj V)) =
        (𝟙 _ ≫ (L).map ((p).hom.app V) ≫ 𝟙 _ ≫ (θ).hom.app ((F₀).obj V)) ≫
          (Indₖ).map ((k).hom.app V)
      simp only [Category.id_comp, Category.assoc]
      exact (bernsteinLieRestrictionTensor_square D hD hDfin S hS hSfin H r s hrs
        hP hQ hP₀ hQ₀ hp hq ip iq hC hB hder hconj i₀ h₀ T V).symm) P' n
  rw [hθ₁, hθ₂]
  change (L).map p₁.hom ≫ q₁.hom ≫ ((DIndₖ) n).map ((k).hom.app X) =
    (e).hom.app (((DInd) n).obj X) ≫ (Fₖ).map p₂.hom ≫ q₂.hom
  exact (Category.assoc _ _ _).symm.trans hc

section Contragredient

local notation "Tᵛ" => finiteDualModule hC T
local notation "T₀ᵛ" => finiteDualModule hB (T₀)
local notation "Tₖᵛ" => finiteDualModule hC (Tₖ)
local notation "T₀ₖᵛ" => finiteDualModule hB (T₀ₖ)
local notation "G" => tensorRight (Tᵛ) hC
local notation "G₀" => tensorRight (T₀ᵛ) hB
local notation "Gₖ" => tensorRight (Tₖᵛ) hC
local notation "G₀ₖ" => tensorRight (T₀ₖᵛ) hB
local notation "eᵛ" => restrictLieTensorDualIso H.incl ip hp hC T
local notation "kᵛ" => RationalInduction.zuckermanLieRestrictionCoefficientIso H r s hrs hB hp hq ip iq T
local notation "e₁" => restrictLieTensorIso H.incl ip hp hC (Tᵛ)
local notation "k₁" => bernsteinLieRestrictionCoefficientIso H r s hrs hp hq ip iq hB (Tᵛ)
local notation "e₂" => restrictLieFiniteDualIso H.incl ip hp hC T
local notation "d₁" => tensorRightFactorNatTrans hB (Iso.hom (restrictCompactFiniteDualIso r hC hB T))
local notation "d₂" => tensorRightFactorNatTrans hB (Iso.hom (restrictCompactFiniteDualIso s hC hB (Tₖ)))
local notation "d₃" => tensorRightFactorNatTrans hB
  (CategoryTheory.Functor.map (restrictCompactFunctor s) (Iso.hom (e₂)))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
omit [EnoughProjectives (Representations.{u} Q)] [EnoughProjectives (Representations.{u} Q₀)] in
private theorem bernsteinLieRestrictionContragredient_coefficient (X : Representations.{u} Q) :
    (L₀).map ((d₁).app X) ≫ (kᵛ).hom.app X =
      (k₁).hom.app X ≫ (d₃).app ((L₀).obj X) ≫ (d₂).app ((L₀).obj X) := by
  apply hom_ext
  apply TensorProduct.ext'
  intro x φ
  rfl

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the contragredient Bernstein projection uses the same
coefficient comparison as restriction of the contragredient Zuckerman projection. -/
theorem bernsteinDerivedLieRestrictionContragredient_square
    [(restrictLieFunctor (P := P) (Q := P₀) H.incl ip hp).PreservesHomology]
    [(restrictLieFunctor (P := Q) (Q := Q₀) H.incl iq hq).PreservesHomology]
    [(restrictLieFunctor (P := Q) (Q := Q₀) H.incl iq hq).PreservesProjectiveObjects]
    (X : Representations.{u} Q) (J : ProjectiveResolution X) (n : ℕ) :
    (L).map (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hC hB T J n).hom ≫ ((Θ) n).hom.app ((G₀).obj X) ≫
      ((DIndₖ) n).map ((kᵛ).hom.app X) =
    (eᵛ).hom.app (((DInd) n).obj X) ≫ (Gₖ).map (((Θ) n).hom.app X) ≫
      (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin s hP₀ hQ₀
        i₀ h₀ hC hB (Tₖ) ((L₀).mapProjectiveResolution J) n).hom := by
  let D₁ := (DInd) n
  let D₂ := (DIndₖ) n
  let Y := (L₀).obj X
  let J₀ := (L₀).mapProjectiveResolution J
  let Sₖ := (L).obj (Tᵛ)
  let _ : FiniteDimensional ℂ Sₖ.V := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))
  let u₁ := (bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (Tᵛ) J n).hom
  let u₂ := (bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin s hP₀ hQ₀ i₀ h₀ hC hB Sₖ J₀ n).hom
  let u₃ := (bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin s hP₀ hQ₀ i₀ h₀ hC hB (Tₖᵛ) J₀ n).hom
  let a := ((Θ) n).hom
  let f := tensorRightFactorNatTrans hC (e₂).hom
  have h₁ := bernsteinDerivedContragredientProjectionObj_hom D hD hDfin S hS hSfin r hP hQ
    i₀ h₀ hC hB T J n
  have h₂ := bernsteinDerivedContragredientProjectionObj_hom D hD hDfin S hS hSfin s hP₀ hQ₀
    i₀ h₀ hC hB (Tₖ) J₀ n
  rw [h₁, h₂]
  have hL : (L).map (D₁.map ((d₁).app X)) ≫ a.app ((G₀).obj X) =
      a.app ((tensorRight (restrictCompact r (Tᵛ)) hB).obj X) ≫ D₂.map ((L₀).map ((d₁).app X)) :=
    a.naturality ((d₁).app X)
  have hK : (L₀).map ((d₁).app X) ≫ (kᵛ).hom.app X =
      (k₁).hom.app X ≫ (d₃).app Y ≫ (d₂).app Y :=
    bernsteinLieRestrictionContragredient_coefficient H r s hrs hp hq ip iq hC hB T X
  have hK' : D₂.map ((L₀).map ((d₁).app X)) ≫ D₂.map ((kᵛ).hom.app X) =
      D₂.map ((k₁).hom.app X) ≫ D₂.map ((d₃).app Y) ≫ D₂.map ((d₂).app Y) := by
    simpa only [Functor.map_comp] using congrArg D₂.map hK
  have hRaw : (L).map u₁ ≫ a.app ((tensorRight (restrictCompact r (Tᵛ)) hB).obj X) ≫
      D₂.map ((k₁).hom.app X) =
    (e₁).hom.app (D₁.obj X) ≫ (tensorRight Sₖ hC).map (a.app X) ≫ u₂ :=
    bernsteinDerivedLieRestrictionTensor_square D hD hDfin S hS hSfin H r s hrs
      hP hQ hP₀ hQ₀ hp hq ip iq hC hB hder hconj i₀ h₀ (Tᵛ) X J n
  have hF : f.app (D₂.obj Y) ≫ u₃ = u₂ ≫ D₂.map ((d₃).app Y) :=
    bernsteinDerivedTensorProjection_factorIso D hD hDfin S hS hSfin s hP₀ hQ₀
      i₀ h₀ hC hB (e₂) J₀ n
  have hE : (eᵛ).hom.app (D₁.obj X) = (e₁).hom.app (D₁.obj X) ≫ f.app ((L).obj (D₁.obj X)) := rfl
  have hn : f.app ((L).obj (D₁.obj X)) ≫ (Gₖ).map (a.app X) =
      (tensorRight Sₖ hC).map (a.app X) ≫ f.app (D₂.obj Y) := (f.naturality (a.app X)).symm
  change (L).map (u₁ ≫ D₁.map ((d₁).app X)) ≫ a.app ((G₀).obj X) ≫ D₂.map ((kᵛ).hom.app X) =
    (eᵛ).hom.app (D₁.obj X) ≫ (Gₖ).map (a.app X) ≫ u₃ ≫ D₂.map ((d₂).app Y)
  rw [(L).map_comp, hE]
  exact pasteTensorComparison hL hK' hRaw hF hn

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- A transpose transported by the ambient projection is transported by the
compact projection after restricting the coefficient morphism. -/
theorem bernsteinDerivedLieRestrictionContragredient_transport
    [(restrictLieFunctor (P := P) (Q := P₀) H.incl ip hp).PreservesHomology]
    [(restrictLieFunctor (P := Q) (Q := Q₀) H.incl iq hq).PreservesHomology]
    [(restrictLieFunctor (P := Q) (Q := Q₀) H.incl iq hq).PreservesProjectiveObjects]
    (X : Representations.{u} Q) (J : ProjectiveResolution X) (n : ℕ)
    (a : X ⟶ (G₀).obj X) (b : ((DInd) n).obj X ⟶ (G).obj (((DInd) n).obj X))
    (h : b ≫ (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hC hB T J n).hom = ((DInd) n).map a) :
    (L).map b ≫ (eᵛ).hom.app (((DInd) n).obj X) ≫ (Gₖ).map (((Θ) n).hom.app X) ≫
      (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin s hP₀ hQ₀
        i₀ h₀ hC hB (Tₖ) ((L₀).mapProjectiveResolution J) n).hom =
    ((Θ) n).hom.app X ≫ ((DIndₖ) n).map ((L₀).map a ≫ (kᵛ).hom.app X) := by
  let D₁ := (DInd) n
  let D₂ := (DIndₖ) n
  let Y := (L₀).obj X
  let p₁ := (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin r hP hQ
    i₀ h₀ hC hB T J n).hom
  let q := (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin s hP₀ hQ₀
    i₀ h₀ hC hB (Tₖ) ((L₀).mapProjectiveResolution J) n).hom
  let c := ((Θ) n).hom
  have h₁ : (eᵛ).hom.app (D₁.obj X) ≫ (Gₖ).map (c.app X) ≫ q =
      (L).map p₁ ≫ c.app ((G₀).obj X) ≫ D₂.map ((kᵛ).hom.app X) :=
    (bernsteinDerivedLieRestrictionContragredient_square D hD hDfin S hS hSfin H r s hrs
      hP hQ hP₀ hQ₀ hp hq ip iq hC hB hder hconj i₀ h₀ T X J n).symm
  have h₂ : (L).map b ≫ (L).map p₁ = (L).map (D₁.map a) :=
    ((L).map_comp b p₁).symm.trans (congrArg ((L).map) h)
  have h₃ : (L).map (D₁.map a) ≫ c.app ((G₀).obj X) = c.app X ≫ D₂.map ((L₀).map a) :=
    c.naturality a
  change (L).map b ≫ (eᵛ).hom.app (D₁.obj X) ≫ (Gₖ).map (c.app X) ≫ q =
    c.app X ≫ D₂.map ((L₀).map a ≫ (kᵛ).hom.app X)
  rw [h₁, reassoc_of% h₂, reassoc_of% h₃, D₂.map_comp]

end Contragredient

end Derived

end ClassicalFPP.PairHecke
