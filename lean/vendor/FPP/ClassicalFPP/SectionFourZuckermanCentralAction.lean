import ClassicalFPP.SectionFourDerivedCentralScalars
import ClassicalFPP.EnvelopingActionCoaction
import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.RationalCoinducedInfinitesimalCharacter
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

noncomputable section

open CategoryTheory LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]

private theorem intertwiner_enveloping {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (e : g →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (hf : ∀ x v, f (d x v) = e x (f v))
    (a : UniversalEnvelopingAlgebra ℂ g) (v : V) :
    f (UniversalEnvelopingAlgebra.lift ℂ d a v) =
      UniversalEnvelopingAlgebra.lift ℂ e a (f v) := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | ι x => simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using hf x v
  | algebraMap z => simp only [AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, map_one]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g))
  (hfixed : (EnvelopingCoaction.comodule P.adjoint hP).coact z.val = z.val ⊗ₜ[ℂ] (1 : A))

/-- A central element fixed by the actual compact adjoint coaction acts
as an endomorphism of every algebraic-pair representation. -/
def envelopingCentralMap (X : Representations.{u} P) : X ⟶ X := by
  let d := UniversalEnvelopingAlgebra.lift ℂ X.action
  refine ofMap (d z.val) ⟨?_, ?_⟩
  · intro x v
    have h := congrArg d (Subalgebra.mem_center_iff.mp z.property
      (UniversalEnvelopingAlgebra.ι ℂ x))
    dsimp [d] at h
    simp only [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] at h
    exact (congrArg (fun f : Module.End ℂ X.V ↦ f v) h).symm
  · letI := P.adjoint
    letI := X.coaction
    letI := EnvelopingCoaction.comodule P.adjoint hP
    letI := tensor ℂ A g X.V
    obtain ⟨F, hF⟩ := X.covariance
    have hr := EnvelopingCoaction.action_rational P.adjoint hP X.coaction X.action
      (fun x v ↦ by
        have hv : F (x ⊗ₜ[ℂ] v) = X.action x v := by
          change F.toLinearMap (x ⊗ₜ[ℂ] v) = _
          rw [hF]
          rfl
        have h := (F.map_coact_apply (x ⊗ₜ[ℂ] v)).symm
        rw [hv] at h
        simpa only [hF, tensor_coact, tensorCoact_tmul, LinearMap.rTensor_def] using h)
    let a := TensorProduct.lift d.toLinearMap
    have ht (w : X.V ⊗[ℂ] A) :
        a.rTensor A (tensorCombine ((z.val ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] w)) =
          (d z.val).rTensor A w := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add w t hw ht => simp only [TensorProduct.tmul_add, map_add, hw, ht]
      | tmul v b =>
        simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, TensorProduct.lift.tmul, one_mul]
        rfl
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun hr (z.val ⊗ₜ[ℂ] v)
    simp only [LinearMap.comp_apply, tensor_coact, tensorCoact_tmul,
      TensorProduct.lift.tmul] at h
    rw [hfixed] at h
    exact ((ht (X.coact v)).symm.trans h).symm

/-- The original enveloping-central action is natural in the joint module. -/
def envelopingCentralNatTrans : 𝟭 (Representations.{u} P) ⟶ 𝟭 (Representations.{u} P) where
  app := envelopingCentralMap hP z hfixed
  naturality {X Y} f := by
    apply hom_ext
    apply LinearMap.ext
    intro v
    exact (intertwiner_enveloping X.action Y.action (linearMap f)
      (morphism_intertwines f).1 z.val v).symm

/-- Fixedness of the original enveloping-central element is retained under
the actual compact-group restriction. -/
theorem envelopingCentral_fixed_compactRestriction
    (r : GKCoordinates.CompactRestriction P Q)
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hq : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (a : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g))
    (ha : (EnvelopingCoaction.comodule P.adjoint hp).coact a.val = a.val ⊗ₜ[ℂ] (1 : A)) :
    (EnvelopingCoaction.comodule Q.adjoint hq).coact a.val = a.val ⊗ₜ[ℂ] (1 : B) := by
  change EnvelopingCoaction.algebraMap Q.adjoint hq a.val = _
  rw [r.enveloping_adjoint hp hq a.val]
  change TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap
    ((EnvelopingCoaction.comodule P.adjoint hp).coact a.val) = _
  rw [ha, TensorProduct.map_tmul, LinearMap.id_apply]
  change a.val ⊗ₜ[ℂ] r.coordinate 1 = a.val ⊗ₜ[ℂ] (1 : B)
  rw [map_one]

private theorem centralMap_universal
    (r : GKCoordinates.CompactRestriction P Q)
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hq : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (a : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g))
    (ha : (EnvelopingCoaction.comodule P.adjoint hp).coact a.val = a.val ⊗ₜ[ℂ] (1 : A))
    (Y : Representations.{u} Q) {X : Representations.{u} P} {e : X.V →ₗ[ℂ] Y.V}
    (hY : IsZuckerman r.coordinate.toCoalgHom.toLinearMap Y X e) :
    hY.map hY (envelopingCentralMap hq a
      (envelopingCentral_fixed_compactRestriction r hp hq a ha) Y) =
    envelopingCentralMap hp a ha X := by
  apply hY.hom_ext
  have hmap := hY.counit_map hY
    (envelopingCentralMap hq a (envelopingCentral_fixed_compactRestriction r hp hq a ha) Y)
  apply LinearMap.ext
  intro v
  exact (LinearMap.congr_fun hmap v).trans
    (intertwiner_enveloping X.action Y.action e hY.1.1 a.val v).symm

set_option maxHeartbeats 475000 in
/-- The original Zuckerman counit intertwines the actual central action;
its universal property identifies that action on the Zuckerman module. -/
theorem zuckermanFunctor_envelopingCentralMap
    (r : GKCoordinates.CompactRestriction P Q)
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hq : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (a : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g))
    (ha : (EnvelopingCoaction.comodule P.adjoint hp).coact a.val = a.val ⊗ₜ[ℂ] (1 : A))
    (Y : Representations.{u} Q) :
    (zuckermanFunctor.{u, u} (P := P) (Q := Q) hp r.coordinate.toCoalgHom.toLinearMap).map
      (envelopingCentralMap (P := Q) hq a (envelopingCentral_fixed_compactRestriction r hp hq a ha) Y) =
    envelopingCentralMap (P := P) hp a ha
      ((zuckermanFunctor.{u, u} (P := P) (Q := Q) hp r.coordinate.toCoalgHom.toLinearMap).obj Y) := by
  exact centralMap_universal r hp hq a ha Y
    (isZuckerman_zuckermanModule.{u, u} (P := P) Y hp r.coordinate.toCoalgHom.toLinearMap)

/-- The ordinary Zuckerman functor preserves the infinitesimal character.
The compact adjoint coaction fixes the enveloping centre. -/
theorem zuckermanFunctor_hasInfinitesimalCharacter
    (r : GKCoordinates.CompactRestriction P Q)
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hcentre : ∀ a : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
      (EnvelopingCoaction.comodule P.adjoint hp).coact a.val = a.val ⊗ₜ[ℂ] (1 : A))
    (Y : Representations.{u} Q)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter Y.action χ) :
    HasInfinitesimalCharacter
      ((zuckermanFunctor hp r.coordinate.toCoalgHom.toLinearMap).obj Y).action χ := by
  let X := (zuckermanFunctor hp r.coordinate.toCoalgHom.toLinearMap).obj Y
  let hY := isZuckerman_zuckermanModule Y hp r.coordinate.toCoalgHom.toLinearMap
  intro a v
  have h : envelopingCentralMap hp a (hcentre a) X = χ a • 𝟙 X := by
    apply hY.hom_ext
    apply LinearMap.ext
    intro w
    let e : X.V →ₗ[ℂ] Y.V := Y.zuckermanCounit hp r.coordinate.toCoalgHom.toLinearMap
    change e (UniversalEnvelopingAlgebra.lift ℂ X.action a.val w) = e (χ a • w)
    exact (intertwiner_enveloping X.action Y.action e hY.1.1 a.val w).trans
      ((hχ a (e w)).trans (e.map_smul (χ a) w).symm)
  exact LinearMap.congr_fun (congrArg linearMap h) v

/-- A fixed central element retains its scalar under right derived
Zuckerman induction in every degree. -/
theorem zuckermanDerived_envelopingCentral_scalar
    (r : GKCoordinates.CompactRestriction P Q)
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hq : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hcentre : ∀ a : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
      (EnvelopingCoaction.comodule P.adjoint hp).coact a.val = a.val ⊗ₜ[ℂ] (1 : A))
    (X : Representations.{u} Q)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) (c : ℂ)
    (hs : ∀ v, UniversalEnvelopingAlgebra.lift ℂ X.action z.val v = c • v) (n : ℕ)
    (v : ((zuckermanDerived hp hq r.coordinate.toCoalgHom.toLinearMap n).obj X).V) :
    UniversalEnvelopingAlgebra.lift ℂ
      ((zuckermanDerived hp hq r.coordinate.toCoalgHom.toLinearMap n).obj X).action z.val v = c • v := by
  letI := enoughInjectives hq
  let Γ := zuckermanFunctor (Q := Q) hp r.coordinate.toCoalgHom.toLinearMap
  let a : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) := z - algebraMap ℂ _ c
  let η := envelopingCentralNatTrans hq a
    (envelopingCentral_fixed_compactRestriction r hp hq a (hcentre a))
  let θ := envelopingCentralNatTrans hp a (hcentre a)
  have hz : η.app X = 0 := by
    apply hom_ext
    apply LinearMap.ext
    intro w
    change UniversalEnvelopingAlgebra.lift ℂ X.action
      (z.val - algebraMap ℂ _ c) w = 0
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, hs w, sub_self]
  have h := ClassicalFPP.RightDerived.rightDerived_preserves_central_annihilator Γ η θ
    (fun Y ↦ zuckermanFunctor_envelopingCentralMap r hp hq a (hcentre a) Y) X hz n
  have hv := LinearMap.congr_fun (congrArg linearMap h) v
  change UniversalEnvelopingAlgebra.lift ℂ
    ((zuckermanDerived hp hq r.coordinate.toCoalgHom.toLinearMap n).obj X).action
      (z.val - algebraMap ℂ _ c) v = 0 at hv
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply] at hv
  exact sub_eq_zero.mp hv

/-- Derived Zuckerman induction preserves the full infinitesimal
character when the actual compact adjoint coaction fixes the enveloping
centre. No injective resolution is assumed to remain in one character
subcategory. -/
theorem zuckermanDerived_hasInfinitesimalCharacter
    (r : GKCoordinates.CompactRestriction P Q)
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hq : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hcentre : ∀ a : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
      (EnvelopingCoaction.comodule P.adjoint hp).coact a.val = a.val ⊗ₜ[ℂ] (1 : A))
    (X : Representations.{u} Q)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter X.action χ) (n : ℕ) :
    HasInfinitesimalCharacter
      ((zuckermanDerived hp hq r.coordinate.toCoalgHom.toLinearMap n).obj X).action χ :=
  fun z v ↦ zuckermanDerived_envelopingCentral_scalar r hp hq hcentre X z (χ z) (hχ z) n v

end ClassicalFPP.Representations
