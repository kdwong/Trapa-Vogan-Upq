import ClassicalFPP.ZuckermanHomotopy

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {B g h : Type*} [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation] {j : h →ₗ⁅ℂ⁆ g}
  {M M' : Representations.{u} P} {Z Z' : Representations.{u} Q}

/-- Isomorphic coinducing coefficients give isomorphic coinduced modules,
with the isomorphism characterized by the specified counits. -/
theorem exists_coinduced_iso_with_counit
    (e : M.V →ₗ[ℂ] Z.V) (e' : M'.V →ₗ[ℂ] Z'.V)
    (he : IntertwinesRestriction j LinearMap.id M Z e)
    (he' : IntertwinesRestriction j LinearMap.id M' Z' e')
    (U : ∀ (Y : Representations.{u} P) (f : Y.V →ₗ[ℂ] Z.V),
      IntertwinesRestriction j LinearMap.id Y Z f →
        ∃! F : Y.V →ₗ[ℂ] M.V, Y.Intertwines M F ∧ e.comp F = f)
    (U' : ∀ (Y : Representations.{u} P) (f : Y.V →ₗ[ℂ] Z'.V),
      IntertwinesRestriction j LinearMap.id Y Z' f →
        ∃! F : Y.V →ₗ[ℂ] M'.V, Y.Intertwines M' F ∧ e'.comp F = f)
    (E : Z ≅ Z') :
    ∃ J : M ≅ M', e'.comp (linearMap J.hom) = (linearMap E.hom).comp e := by
  have compRestriction {N : Representations.{u} P} {W W' : Representations.{u} Q}
      {f : N.V →ₗ[ℂ] W.V} {k : W.V →ₗ[ℂ] W'.V}
      (hf : IntertwinesRestriction j LinearMap.id N W f) (hk : W.Intertwines W' k) :
      IntertwinesRestriction j LinearMap.id N W' (k.comp f) := by
    refine ⟨fun x v ↦ (congrArg k (hf.1 x v)).trans (hk.1 x (f v)), ?_⟩
    rw [← LinearMap.comp_assoc, hk.2, LinearMap.comp_assoc, hf.2,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]
  obtain ⟨F, ⟨hF, eF⟩, _⟩ := U' M _ (compRestriction he (morphism_intertwines E.hom))
  obtain ⟨G, ⟨hG, eG⟩, _⟩ := U M' _ (compRestriction he' (morphism_intertwines E.inv))
  have eGF : e.comp (G.comp F) = e := by
    have w : (linearMap E.inv).comp (linearMap E.hom) = LinearMap.id := congrArg linearMap E.hom_inv_id
    rw [← LinearMap.comp_assoc, eG, LinearMap.comp_assoc, eF, ← LinearMap.comp_assoc, w, LinearMap.id_comp]
  have eFG : e'.comp (F.comp G) = e' := by
    have w : (linearMap E.hom).comp (linearMap E.inv) = LinearMap.id := congrArg linearMap E.inv_hom_id
    rw [← LinearMap.comp_assoc, eF, LinearMap.comp_assoc, eG, ← LinearMap.comp_assoc, w, LinearMap.id_comp]
  obtain ⟨_, _, u⟩ := U M e he
  obtain ⟨_, _, u'⟩ := U' M' e' he'
  refine ⟨⟨ofMap F hF, ofMap G hG, ?_, ?_⟩, eF⟩
  · exact hom_ext ((u _ ⟨intertwines_comp hG hF, eGF⟩).trans
      (u _ ⟨intertwines_id M, e.comp_id⟩).symm)
  · exact hom_ext ((u' _ ⟨intertwines_comp hF hG, eFG⟩).trans
      (u' _ ⟨intertwines_id M', e'.comp_id⟩).symm)

/-- An isomorphism of the inducing modules yields an isomorphism of their coinduced realizations. -/
theorem IsCoinduced.nonempty_iso (h : IsCoinduced j Z M) (h' : IsCoinduced j Z' M') (E : Z ≅ Z') :
    Nonempty (M ≅ M') := by
  obtain ⟨e, he, U⟩ := h
  obtain ⟨e', he', U'⟩ := h'
  obtain ⟨J, _⟩ := exists_coinduced_iso_with_counit e e' he he' U U' E
  exact ⟨J⟩

end ClassicalFPP.Representations

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

theorem normalizedInflation_nonempty_iso {Z : Representations.{v} Q.leviPair}
    {W W' : Representations.{v} Q.parabolicPair}
    (h : Q.IsNormalizedInflation Z W) (h' : Q.IsNormalizedInflation Z W') :
    Nonempty (W ≅ W') := by
  obtain ⟨e, he, ce⟩ := h
  obtain ⟨e', he', ce'⟩ := h'
  let E := e.symm.trans e'
  have hE (v : Z.V) : E (e v) = e' v := by simp [E]
  have hEL : E.toLinearMap.comp e.toLinearMap = e'.toLinearMap := LinearMap.ext hE
  refine ⟨Representations.isoOfLinearEquiv E ⟨?_, ?_⟩⟩
  · intro Y w
    obtain ⟨v, rfl⟩ := e.surjective w
    change E (W.action Y (e v)) = W'.action Y (E (e v))
    rw [he, hE, hE, he']
  · apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    have hc := LinearMap.congr_fun ce v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
    change W'.coact (E (e v)) = TensorProduct.map E.toLinearMap LinearMap.id (W.coact (e v))
    rw [hE, hc, TensorProduct.map_map, hEL, LinearMap.id_comp]
    exact LinearMap.congr_fun ce' v

/-- Independence of the normalized inflation, the coinduced realization, and the resolution. -/
theorem equiv_of_isCohomologicallyInduced
    {Z : Representations.{max a g v} Q.leviPair} {X Y : Representations.{max a g v} P.pairCoordinates}
    {n : ℕ} (hX : Q.IsCohomologicallyInduced n Z X) (hY : Q.IsCohomologicallyInduced n Z Y) :
    ∃ E : X.V ≃ₗ[ℂ] Y.V, X.Intertwines Y E.toLinearMap := by
  obtain ⟨W, M, hw, hm, hx⟩ := hX
  obtain ⟨W', M', hw', hm', hy⟩ := hY
  obtain ⟨E⟩ := Q.normalizedInflation_nonempty_iso hw hw'
  obtain ⟨F⟩ := Representations.IsCoinduced.nonempty_iso hm hm' E
  exact Representations.equiv_of_isDerivedZuckerman_of_iso.{a, max g v}
    P.preservesBracket Q.restriction.toCoalgHom.toLinearMap F hx hy

end ClassicalFPP.ProperThetaStableParabolic
