import ClassicalFPP.CofreeLieAction
import ClassicalFPP.RationalPairCore

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalAdjunction

attribute [local instance 100] LieRing.ofAssociativeRing

universe a v

variable {A : Type a} {B 𝔤 𝔥 : Type*} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔥] [LieAlgebra ℂ 𝔥]
  {P : GKCoordinates A 𝔤} [R : P.Presentation] {Q : GKCoordinates B 𝔥} [Q.Presentation] (Z : Representations.{max a v} Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  {H : Type (max a v)} [AddCommGroup H] [Module ℂ H]
  (σ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ H) (e : H →ₗ[ℂ] Z.V) (r : A →ₗ[ℂ] B)

local notation "T" => H ⊗[ℂ] A
local notation "d" => CofreeLieAction.action P.adjoint hP σ
local instance : TauCeti.Comodule ℂ A T := cofree (B := A) (H := H)

private abbrev evaluation : T →ₗ[ℂ] Z.V := e.comp cofreeCounit

private def equations : Submodule ℂ T :=
  LinearMap.ker (Z.coact.comp (evaluation Z e) -
    (TensorProduct.map (evaluation Z e) r).comp (coact (C := A))) ⊓
  ⨅ D : AlgebraicGroupLieAlgebra ℂ A,
    LinearMap.ker (d (P.inclusion D) - coactComponent (tangentFunctional A D))

private abbrev core : TauCeti.Subcomodule ℂ A T := stableCore d (equations Z hP σ e r)

private theorem core_differential (D : AlgebraicGroupLieAlgebra ℂ A) (t : T) (ht : t ∈ core Z hP σ e r) :
    d (P.inclusion D) t = coactComponent (tangentFunctional A D) t := by
  have h := (stableCore_le d (equations Z hP σ e r) ht).2
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp h) D))

private theorem core_evaluate (t : T) (ht : t ∈ core Z hP σ e r) :
    Z.coact (evaluation Z e t) = TensorProduct.map (evaluation Z e) r (coact (C := A) t) :=
  sub_eq_zero.mp (LinearMap.mem_ker.mp (stableCore_le d (equations Z hP σ e r) ht).1)

/-- The rational Lie-stable subspace of the cofree comodule on which the
compact differential agrees and evaluation is equivariant. -/
def module : Representations.{max a v} P :=
  Representations.ofStableSubcomodule (P := P) d (core Z hP σ e r)
    (fun x _ ht ↦ action_mem_stableCore d (equations Z hP σ e r) x ht)
    (core_differential Z hP σ e r) (CofreeLieAction.covariance P.adjoint hP σ)

private theorem module_coaction :
    (module Z hP σ e r).coaction = (core Z hP σ e r).instComodule :=
  R.action_injective (Representations.action_coaction (module Z hP σ e r))

private abbrev inclusion :
    letI := (module Z hP σ e r).coaction
    Hom ℂ A (module Z hP σ e r).V T :=
  letI := (module Z hP σ e r).coaction
  ⟨(core Z hP σ e r).subtype.toLinearMap, by
    change _ ∘ₗ (module Z hP σ e r).coact = _
    unfold Representations.coact
    rw [module_coaction]
    exact (core Z hP σ e r).subtype.map_coact⟩

/-- Evaluation after applying the coalgebra counit. -/
abbrev counit : (module Z hP σ e r).V →ₗ[ℂ] Z.V :=
  letI := (module Z hP σ e r).coaction
  (evaluation Z e).comp (inclusion Z hP σ e r).toLinearMap

/-- The ordinary inclusion into the containing cofree module. -/
abbrev cofreeInclusion : (module Z hP σ e r).V →ₗ[ℂ] T :=
  (core Z hP σ e r).toSubmodule.subtype

theorem cofreeInclusion_injective :
    Function.Injective (cofreeInclusion Z hP σ e r) :=
  Subtype.val_injective

theorem cofreeInclusion_action (x : 𝔤) (y : (module Z hP σ e r).V) :
    cofreeInclusion Z hP σ e r ((module Z hP σ e r).action x y) =
      d x (cofreeInclusion Z hP σ e r y) := rfl

/-- An intertwiner into the rational adjoint is recovered in the
containing cofree comodule by applying its evaluated coefficient to
the source coaction. -/
theorem cofreeInclusion_intertwiner (Y : Representations.{max a v} P)
    (F : Y.V →ₗ[ℂ] (module Z hP σ e r).V) (hF : Y.Intertwines (module Z hP σ e r) F)
    (v : Y.V) :
    cofreeInclusion Z hP σ e r (F v) =
      (cofreeCounit.comp ((cofreeInclusion Z hP σ e r).comp F)).rTensor A (Y.coact v) := by
  letI := Y.coaction
  letI := (module Z hP σ e r).coaction
  let G := (inclusion Z hP σ e r).comp (Representations.toComoduleHom hF)
  have h := G.map_coact_apply v
  change G.toLinearMap.rTensor A (Y.coact v) = (cofree (B := A) (H := H)).coact (G v) at h
  change G v = (cofreeCounit.comp G.toLinearMap).rTensor A (Y.coact v)
  rw [LinearMap.rTensor_comp_apply, h, cofreeCounit_coact]

/-- The full coefficient tensor of a vector is recovered by applying the
inducing coaction to its counit. -/
theorem counit_cofreeTensor (x : (module Z hP σ e r).V) :
    Z.coact (counit Z hP σ e r x) = TensorProduct.map e r (cofreeInclusion Z hP σ e r x) := by
  have h := core_evaluate Z hP σ e r _ x.property
  let t := cofreeInclusion Z hP σ e r x
  change Z.coact (counit Z hP σ e r x) =
    TensorProduct.map (evaluation Z e) r ((cofree (B := A) (H := H)).coact t) at h
  have he : TensorProduct.map (evaluation Z e) r =
      (TensorProduct.map e r).comp ((cofreeCounit (B := A) (H := H)).rTensor A) := by
    apply TensorProduct.ext'
    intro u a
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul, evaluation]
  rw [he] at h
  exact h.trans (congrArg (TensorProduct.map e r) (cofreeCounit_coact t))


variable (j : 𝔥 →ₗ⁅ℂ⁆ 𝔤)

theorem counit_intertwines (he : ∀ x w, e (σ (j x) w) = Z.action x (e w)) :
    Representations.IntertwinesRestriction j r (module Z hP σ e r) Z (counit Z hP σ e r) := by
  let _ := (module Z hP σ e r).coaction
  let i := inclusion Z hP σ e r
  constructor
  · intro x w
    change e (cofreeCounit (d (j x) (i w))) = Z.action x (e (cofreeCounit (i w)))
    rw [CofreeLieAction.counit_intertwines, he]
  · apply LinearMap.ext
    intro w
    have h := i.map_coact_apply w
    change i.toLinearMap.rTensor A ((module Z hP σ e r).coact w) = coact (C := A) (i w) at h
    change Z.coact (evaluation Z e (i w)) =
      TensorProduct.map ((evaluation Z e).comp i.toLinearMap) r ((module Z hP σ e r).coact w)
    rw [← LinearMap.map_rTensor, h]
    exact core_evaluate Z hP σ e r (i w) w.property

private theorem lift_range
    (Y : Representations.{max a v} P) {f : Y.V →ₗ[ℂ] Z.V}
    (hf : Representations.IntertwinesRestriction j r Y Z f)
    (G : letI := Y.coaction; Hom ℂ A Y.V T)
    (hl : letI := Y.coaction; ∀ x y, G (Y.action x y) = d x (G y))
    (hc : letI := Y.coaction; (evaluation Z e).comp G.toLinearMap = f) :
    (letI := Y.coaction; G.range ≤ core Z hP σ e r) := by
  let _ := Y.coaction
  apply le_stableCore
  · intro t ht
    obtain ⟨y, rfl⟩ := Hom.mem_range.mp ht
    constructor
    · apply LinearMap.mem_ker.mpr
      change Z.coact (evaluation Z e (G y)) -
        TensorProduct.map (evaluation Z e) r (coact (C := A) (G y)) = 0
      apply sub_eq_zero.mpr
      have h := G.map_coact_apply y
      change G.toLinearMap.rTensor A (Y.coact y) = coact (C := A) (G y) at h
      have h₁ : evaluation Z e (G y) = f y := LinearMap.congr_fun hc y
      rw [h₁, ← h, LinearMap.map_rTensor, hc]
      exact LinearMap.congr_fun hf.2 y
    · apply (Submodule.mem_iInf _).mpr
      intro D
      apply LinearMap.mem_ker.mpr
      change d (P.inclusion D) (G y) - coactComponent (tangentFunctional A D) (G y) = 0
      rw [← hl, RationalComodule.differential_natural D G,
        ← LinearMap.congr_fun (Y.differential D) y, sub_self]
  · intro x t ht
    obtain ⟨y, rfl⟩ := Hom.mem_range.mp ht
    exact Hom.mem_range.mpr ⟨Y.action x y, hl x y⟩

set_option maxHeartbeats 1050000 in
/-- A right adjunction for the underlying Lie actions gives a right adjunction
for rational joint modules. -/
theorem existsUnique_lift
    (Y : Representations.{max a v} P) (f : Y.V →ₗ[ℂ] Z.V)
    (hf : Representations.IntertwinesRestriction j r Y Z f)
    (hLie : ∃! L : Y.V →ₗ[ℂ] H, (∀ x y, L (Y.action x y) = σ x (L y)) ∧ e.comp L = f) :
    ∃! F : Y.V →ₗ[ℂ] (module Z hP σ e r).V,
      Y.Intertwines (module Z hP σ e r) F ∧ (counit Z hP σ e r).comp F = f := by
  obtain ⟨L, ⟨hL, he⟩, hu⟩ := hLie
  let _ := Y.coaction
  let G := cofreeLift (B := A) L
  let _ := (module Z hP σ e r).coaction
  let i := inclusion Z hP σ e r
  have hl (x : 𝔤) (y : Y.V) : G (Y.action x y) = d x (G y) :=
    CofreeLieAction.lift_intertwines σ Y L hP hL x y
  have hc : (evaluation Z e).comp G.toLinearMap = f := by
    apply LinearMap.ext
    intro y
    change e (cofreeCounit (G y)) = f y
    rw [cofreeLift_counit]
    exact LinearMap.congr_fun he y
  let J := G.codRestrict (core Z hP σ e r) fun y ↦
    lift_range Z hP σ e r j Y hf G hl hc (Hom.mem_range.mpr ⟨y, rfl⟩)
  refine ⟨J.toLinearMap, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y
    apply Subtype.ext
    change G (Y.action x y) = d x (G y)
    exact hl x y
  · unfold Representations.coact
    rw [module_coaction]
    exact J.map_coact.symm
  · exact hc
  · intro F hF
    let G' := i.comp (Representations.toComoduleHom hF.1)
    let L' := cofreeCounit.comp G'.toLinearMap
    have h' : L' = L := by
      apply hu L'
      refine ⟨fun x y ↦ ?_, ?_⟩
      · have h : i (F (Y.action x y)) = d x (i (F y)) := congrArg i (hF.1.1 x y)
        change cofreeCounit (i (F (Y.action x y))) = σ x (cofreeCounit (i (F y)))
        rw [h, CofreeLieAction.counit_intertwines]
      · apply LinearMap.ext
        intro y
        change e (cofreeCounit (i (F y))) = f y
        exact LinearMap.congr_fun hF.2 y
    have hG : G' = G := by
      rw [← cofreeLift_unique G']
      exact congrArg (cofreeLift (B := A)) h'
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact DFunLike.congr_fun hG y

end ClassicalFPP.RationalAdjunction
