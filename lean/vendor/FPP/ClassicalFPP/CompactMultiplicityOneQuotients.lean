import LanglandsLean.RepresentationTheory.HarishChandra.Modules.SimpleQuotients
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.PairKernels
import ClassicalFPP.SectionThreeRealization

noncomputable section

open CategoryTheory Langlands.HarishChandra

namespace ClassicalFPP.Representations

universe u v

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

theorem surjective_of_nonzero_of_irreducible
    {V W : Representations.{u} P} (f : V ⟶ W) (hW : W.IsIrreducible) (hf : f ≠ 0) :
    Function.Surjective (linearMap f) :=
  hW.surjective f hf

/-- Two irreducible quotients containing the same compact type of
multiplicity one in the original module are isomorphic. -/
theorem nonempty_iso_of_irreducible_quotients_of_compact_multiplicity_one
    {V Y₁ Y₂ : Representations.{u} P}
    (q₁ : V ⟶ Y₁) (q₂ : V ⟶ Y₂)
    (hq₁ : Function.Surjective (linearMap q₁)) (hq₂ : Function.Surjective (linearMap q₂))
    (hY₁ : Y₁.IsIrreducible) (hY₂ : Y₂.IsIrreducible)
    (hred : RationalComodule.IsLinearlyReductive.{u} A)
    {T : Type v} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T)
    (h₁ : letI := c; letI := Y₁.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₁.V, f.toLinearMap ≠ 0)
    (h₂ : letI := c; letI := Y₂.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₂.V, f.toLinearMap ≠ 0)
    (hm : letI := c; letI := V.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T V.V) = 1) :
    Nonempty (Y₁ ≅ Y₂) := by
  let R := (inferInstance : P.Presentation)
  let := c
  let := V.coaction
  let _ : AddCommGroup (TauCeti.Comodule.Hom ℂ A T V.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨a, _, span⟩ := finrank_eq_one_iff'.mp hm
  have survives {Y : Representations.{u} P} (q : V ⟶ Y)
      (hq : Function.Surjective (linearMap q))
      (hy : letI := Y.coaction
        ∃ f : TauCeti.Comodule.Hom ℂ A T Y.V, f.toLinearMap ≠ 0) :
      ∃ t, linearMap q (a t) ≠ 0 := by
    let := Y.coaction
    obtain ⟨f, hf⟩ := hy
    obtain ⟨b, hb⟩ := RationalComodule.postcompose_surjective hred
      (toComoduleHom (morphism_intertwines q)) hq f
    obtain ⟨z, rfl⟩ := span b
    by_contra! hz
    apply hf
    exact LinearMap.ext fun t ↦ (DFunLike.congr_fun hb t).symm.trans
      (((linearMap q).map_smul z (a t)).trans (by rw [hz, smul_zero, LinearMap.zero_apply]))
  let i : (R.action c).IntertwiningMap V.compactAction :=
    ⟨a.toLinearMap, fun k ↦ LinearMap.ext fun t ↦ by
      rw [← V.action_coaction]
      exact (R.colinear_iff c V.coaction _).mp a.map_coact k t⟩
  have := (Representations.simple_iff Y₁).mp hY₁
  have := (Representations.simple_iff Y₂).mp hY₂
  apply (GK.nonempty_iso_iff Y₁ Y₂).mpr
  refine equiv_of_multiplicity (V.isGK.1.semisimple R.pair.reductive) i
    (GK.intertwiner q₁ V.joint_eq.symm Y₁.joint_eq.symm)
    (GK.intertwiner q₂ V.joint_eq.symm Y₂.joint_eq.symm)
    hq₁ hq₂ (survives q₁ hq₁ h₁) (survives q₂ hq₂ h₂) ?_
  intro b
  let f : TauCeti.Comodule.Hom ℂ A T V.V :=
    ⟨b.toLinearMap, (R.colinear_iff c V.coaction _).mpr (by
      rw [V.action_coaction]
      exact fun k t ↦ b.isIntertwining _ _ k t)⟩
  obtain ⟨z, hz⟩ := span f
  have he (t : T) : b t = z • i t := (DFunLike.congr_fun hz t).symm
  exact ⟨z, fun t ↦ by rw [he, map_smul], fun t ↦ by rw [he, map_smul]⟩

end ClassicalFPP.Representations
