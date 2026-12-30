import ClassicalFPP.PairHeckeRestriction
import ClassicalFPP.ZuckermanHomotopy
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Linear.Yoneda

noncomputable section

open CategoryTheory TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [S : Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)

local notation "c" => r.coordinate.toCoalgHom.toLinearMap

@[instance_reducible] private def restrictedCoaction (X : Representations.{u} P) : TauCeti.Comodule ℂ B X.V :=
  let _ := X.coaction
  Corestrict r.coordinate.toCoalgHom

private theorem restrict_covariance (X : Representations.{u} P) (x : g) (v : X.V) :
    (restrictedCoaction r X).coact (X.action x v) =
      (TensorProduct.lift X.action.toLinearMap).rTensor B
        (tensorCombine (Q.adjoint.coact x ⊗ₜ[ℂ] (restrictedCoaction r X).coact v)) := by
  let _ := X.coaction
  let _ := P.adjoint
  let _ := tensor ℂ A g X.V
  let L := TensorProduct.lift X.action.toLinearMap
  obtain ⟨F, hF⟩ := X.covariance
  have h₀ := (F.map_coact_apply (x ⊗ₜ[ℂ] v)).symm
  change X.coact (F.toLinearMap (x ⊗ₜ[ℂ] v)) =
    F.toLinearMap.rTensor A ((tensor ℂ A g X.V).coact (x ⊗ₜ[ℂ] v)) at h₀
  rw [hF, tensor_coact, tensorCoact_tmul] at h₀
  have hv : X.coact (X.action x v) =
      L.rTensor A (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] X.coact v)) := h₀
  have h : (c).lTensor X.V (L.rTensor A (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] X.coact v))) =
      L.rTensor B ((c).lTensor (g ⊗[ℂ] X.V) (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] X.coact v))) :=
    LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor (g ⊗[ℂ] X.V) L c).trans
      (LinearMap.rTensor_comp_lTensor (g ⊗[ℂ] X.V) L c).symm) _
  have hc := LinearMap.congr_fun (lTensor_comp_tensorCombine (M := g) (N := X.V) r.coordinate.toAlgHom)
    (P.adjoint.coact x ⊗ₜ[ℂ] X.coact v)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hc
  change (c).lTensor X.V (X.coact (X.action x v)) =
    L.rTensor B (tensorCombine (Q.adjoint.coact x ⊗ₜ[ℂ] (c).lTensor X.V (X.coact v)))
  change (c).lTensor (g ⊗[ℂ] X.V) (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] X.coact v)) =
    tensorCombine ((c).lTensor g (P.adjoint.coact x) ⊗ₜ[ℂ] (c).lTensor X.V (X.coact v)) at hc
  rw [hv, h, hc, LinearMap.congr_fun r.adjoint_eq x]
  rfl

/-- Restriction of the compact group at fixed Lie algebra is corestriction of the coaction. -/
def restrictCompact (X : Representations.{u} P) : Representations.{u} Q :=
  Representations.ofCoefficients (X.V) (X.action)
    (restrictedCoaction r X) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro Y
      apply LinearMap.ext
      intro v
      change X.action (Q.inclusion Y) v =
        LinearMap.tensorComponent (tangentFunctional B Y) (TensorProduct.map LinearMap.id c (X.coact v))
      rw [r.inclusion_eq, LieHom.comp_apply, LinearMap.tensorComponent_map, LinearMap.id_apply, r.tangent_eq]
      exact LinearMap.congr_fun (X.differential (r.tangent Y)) v
    · let _ := Q.adjoint
      let _ := restrictedCoaction r X
      let _ := tensor ℂ B g X.V
      let L := TensorProduct.lift X.action.toLinearMap
      refine ⟨{ toLinearMap := L, map_coact := ?_ }, rfl⟩
      apply TensorProduct.ext'
      intro x v
      change L.rTensor B ((tensor ℂ B g X.V).coact (x ⊗ₜ[ℂ] v)) =
        (restrictedCoaction r X).coact (X.action x v)
      rw [tensor_coact, tensorCoact_tmul]
      exact (restrict_covariance r X x v).symm

theorem restrictCompact_coaction (X : Representations.{u} P) :
    letI := X.coaction
    (restrictCompact r X).coaction = Corestrict (M := X.V) r.coordinate.toCoalgHom := by
  letI := X.coaction
  exact S.action_injective (action_coaction (restrictCompact r X))

theorem restrictCompact_coact (X : Representations.{u} P) :
    (restrictCompact r X).coact = (TensorProduct.map LinearMap.id c).comp X.coact :=
  congrArg (fun d : TauCeti.Comodule ℂ B X.V ↦ d.coact) (restrictCompact_coaction r X)

theorem restrictCompact_intertwines_iff (X : Representations.{u} P) (Y : Representations.{u} Q)
    (f : X.V →ₗ[ℂ] Y.V) :
    (restrictCompact r X).Intertwines Y f ↔ IntertwinesRestriction LieHom.id c X Y f := by
  have h : (TensorProduct.map f LinearMap.id).comp (restrictCompact r X).coact =
      (TensorProduct.map f c).comp X.coact := by
    rw [restrictCompact_coact]
    change (TensorProduct.map f (LinearMap.id : Module.End ℂ B)).comp
      ((TensorProduct.map (LinearMap.id : Module.End ℂ X.V) c).comp X.coact) = _
    rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  exact ⟨fun hf ↦ ⟨hf.1, hf.2.trans h⟩, fun hf ↦ ⟨hf.1, hf.2.trans h.symm⟩⟩

theorem restrictCompact_map {X Y : Representations.{u} P} {f : X.V →ₗ[ℂ] Y.V}
    (hf : X.Intertwines Y f) : (restrictCompact r X).Intertwines (restrictCompact r Y) f := by
  apply (restrictCompact_intertwines_iff r X (restrictCompact r Y) f).mpr
  refine ⟨hf.1, ?_⟩
  rw [restrictCompact_coact]
  change (TensorProduct.map LinearMap.id c).comp (Y.coact.comp f) = _
  rw [hf.2, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
  rfl

/-- Ordinary compact restriction as a functor between algebraic pair categories. -/
def restrictCompactFunctor : Representations.{u} P ⥤ Representations.{u} Q where
  obj := restrictCompact r
  map {X Y} f := ofMap (X := restrictCompact r X) (Y := restrictCompact r Y)
    (linearMap (X := X) (Y := Y) f) (restrictCompact_map r (morphism_intertwines f))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

instance : (restrictCompactFunctor r).Additive where
  map_add := by intros; apply hom_ext; rfl

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Res" => restrictCompactFunctor r
private abbrev zFunctor : Representations.{u} Q ⥤ Representations.{u} P :=
  zuckermanFunctor.{u, u} (Q := Q) hP c

local notation "Γ" => zFunctor r hP

private def toZuckerman (X : Representations.{u} P) (Y : Representations.{u} Q) (f : (Res).obj X ⟶ Y) :
    X ⟶ (Γ).obj Y :=
  let h := isZuckerman_zuckermanModule.{u, u} Y hP c
  let E := (h.2 X (linearMap f)
    ((restrictCompact_intertwines_iff r X Y (linearMap f)).mp (morphism_intertwines f))).exists
  ofMap E.choose E.choose_spec.1

private theorem toZuckerman_counit (X : Representations.{u} P) (Y : Representations.{u} Q)
    (f : (Res).obj X ⟶ Y) :
    (Y.zuckermanCounit.{u, u} hP c).comp (linearMap (toZuckerman r hP X Y f)) = linearMap f :=
  let h := isZuckerman_zuckermanModule.{u, u} Y hP c
  let E := (h.2 X (linearMap f)
    ((restrictCompact_intertwines_iff r X Y (linearMap f)).mp (morphism_intertwines f))).exists
  E.choose_spec.2

private def fromZuckerman (X : Representations.{u} P) (Y : Representations.{u} Q) (f : X ⟶ (Γ).obj Y) :
    (Res).obj X ⟶ Y :=
  let h := isZuckerman_zuckermanModule.{u, u} Y hP c
  ofMap ((Y.zuckermanCounit.{u, u} hP c).comp (linearMap f))
    (intertwines_comp
      ((restrictCompact_intertwines_iff r _ Y _).mpr h.1)
      (restrictCompact_map r (morphism_intertwines f)))

/-- The bijection on equivariant morphisms furnished by the Zuckerman universal property. -/
def restrictionZuckermanHomEquiv (X : Representations.{u} P) (Y : Representations.{u} Q) :
    ((Res).obj X ⟶ Y) ≃ (X ⟶ (Γ).obj Y) where
  toFun := toZuckerman r hP X Y
  invFun := fromZuckerman r hP X Y
  left_inv f := hom_ext (toZuckerman_counit r hP X Y f)
  right_inv f := (isZuckerman_zuckermanModule.{u, u} Y hP c).hom_ext
    (toZuckerman_counit r hP X Y (fromZuckerman r hP X Y f))

/-- Ordinary compact restriction is left adjoint to the algebraic Zuckerman functor. -/
def restrictCompactZuckermanAdjunction : Res ⊣ Γ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := restrictionZuckermanHomEquiv r hP
      homEquiv_naturality_left_symm := by intros; apply hom_ext; rfl
      homEquiv_naturality_right := by
        intro X Y Y' f g
        let h := isZuckerman_zuckermanModule.{u, u} Y hP c
        let h' := isZuckerman_zuckermanModule.{u, u} Y' hP c
        apply h'.hom_ext
        change (Y'.zuckermanCounit.{u, u} hP c).comp
            (linearMap (toZuckerman r hP X Y' (f ≫ g))) =
          (Y'.zuckermanCounit.{u, u} hP c).comp
            ((linearMap (h.map h' g)).comp (linearMap (toZuckerman r hP X Y f)))
        rw [toZuckerman_counit, ← LinearMap.comp_assoc, h.counit_map h' g,
          LinearMap.comp_assoc, toZuckerman_counit, linearMap_comp]
        rfl }

/-- The Zuckerman adjunction identifies the two functors of equivariant linear maps. -/
def zuckermanHomIso (X : Representations.{u} P) :
    Γ ⋙ (linearCoyoneda ℂ _).obj (Opposite.op X) ≅
      (linearCoyoneda ℂ _).obj (Opposite.op ((Res).obj X)) := by
  let a := restrictCompactZuckermanAdjunction r hP
  let e (Y : Representations.{u} Q) : (X ⟶ (Γ).obj Y) ≃ₗ[ℂ] ((Res).obj X ⟶ Y) :=
    { toEquiv := (a.homEquiv X Y).symm
      map_add' := by
        intro f g
        change (a.homEquiv X Y).symm (f + g) =
          (a.homEquiv X Y).symm f + (a.homEquiv X Y).symm g
        simp only [Adjunction.homEquiv_counit, Functor.map_add, Preadditive.add_comp]
      map_smul' := by
        intro z f
        change (a.homEquiv X Y).symm (z • f) = z • (a.homEquiv X Y).symm f
        have h : (Res).map (z • f) = z • (Res).map f := hom_ext rfl
        simp only [Adjunction.homEquiv_counit, h, Linear.smul_comp] }
  refine NatIso.ofComponents (fun Y ↦ (e Y).toModuleIso) ?_
  intro Y W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  exact a.homEquiv_naturality_right_symm g f


/-- The Zuckerman Hom comparison commutes with precomposition in the compact source. -/
theorem zuckermanHomIso_precomp {X X' : Representations.{u} P} (f : X ⟶ X')
    (Y : Representations.{u} Q) (a : X' ⟶ (Γ).obj Y) :
    ((zuckermanHomIso r hP X).hom.app Y).hom (f ≫ a) =
      (Res).map f ≫ ((zuckermanHomIso r hP X').hom.app Y).hom a :=
  (restrictCompactZuckermanAdjunction r hP).homEquiv_naturality_left_symm f a

end ClassicalFPP.Representations
