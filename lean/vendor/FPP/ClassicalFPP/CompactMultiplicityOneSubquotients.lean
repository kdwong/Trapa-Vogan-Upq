import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.PairIrreducibleSubquotientOfVector

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u v

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

/-- For a subquotient retaining a type of multiplicity one, both maps on
the multiplicity spaces are bijective. No simplicity of the type is required. -/
theorem compactHom_of_multiplicity_one
    (hred : IsLinearlyReductive.{u} A) {S V Y : Representations.{u} P}
    (i : S ⟶ V) (q : S ⟶ Y) (hi : Function.Injective (linearMap i))
    (hq : Function.Surjective (linearMap q))
    {T : Type v} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T)
    (hocc : letI := c; letI := Y.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y.V, f.toLinearMap ≠ 0)
    (hm : letI := c; letI := V.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T V.V) = 1) :
    letI := c
    letI := S.coaction
    letI := V.coaction
    letI := Y.coaction
    (Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T S.V) = 1 ∧
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T Y.V) = 1) ∧
    Function.Surjective (postcompose (U := T) (toComoduleHom (morphism_intertwines i))) ∧
    Function.Injective (postcompose (U := T) (toComoduleHom (morphism_intertwines q))) := by
  let := c
  let := S.coaction
  let := V.coaction
  let := Y.coaction
  let E := TauCeti.Comodule.Hom ℂ A T S.V
  let F := TauCeti.Comodule.Hom ℂ A T Y.V
  let H := TauCeti.Comodule.Hom ℂ A T V.V
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup F := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  let j := postcompose (U := T) (toComoduleHom (morphism_intertwines i))
  let p := postcompose (U := T) (toComoduleHom (morphism_intertwines q))
  have hj : Function.Injective j := postcompose_injective _ hi
  have hp : Function.Surjective p := postcompose_surjective hred _ hq
  have : FiniteDimensional ℂ H := FiniteDimensional.of_finrank_pos (hm.symm ▸ Nat.zero_lt_one)
  have : FiniteDimensional ℂ E := FiniteDimensional.of_injective j hj
  have : FiniteDimensional ℂ F := Module.Finite.of_surjective p hp
  obtain ⟨f, hf⟩ := hocc
  have : Nontrivial F := ⟨⟨f, 0, fun he ↦ hf (congrArg TauCeti.Comodule.Hom.toLinearMap he)⟩⟩
  have hl : Module.finrank ℂ H ≤ Module.finrank ℂ F :=
    hm.le.trans (show 1 ≤ Module.finrank ℂ F from Module.finrank_pos)
  have hu := LinearMap.finrank_le_finrank_of_surjective hp
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hj) (hl.trans hu)
  have he' := le_antisymm (he.le.trans hl) hu
  exact ⟨⟨he.trans hm, he'.symm.trans (he.trans hm)⟩,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he').mpr hp⟩

/-- When a simple compact type occurs with multiplicity one, any two
irreducible subquotients containing that type are isomorphic. -/
theorem nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    {V Y₁ Y₂ : Representations.{u} P}
    (hA : RationalComodule.AlgebraicPointsSeparate A)
    (hred : RationalComodule.IsLinearlyReductive.{u} A)
    (hY₁ : Y₁.IsIrreducible) (hY₂ : Y₂.IsIrreducible)
    (hsub₁ : Representations.IsSubquotient Y₁ V)
    (hsub₂ : Representations.IsSubquotient Y₂ V)
    {T : Type v} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T)
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
    (h₁ : letI := c; letI := Y₁.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₁.V, f.toLinearMap ≠ 0)
    (h₂ : letI := c; letI := Y₂.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₂.V, f.toLinearMap ≠ 0)
    (hm : letI := c; letI := V.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T V.V) = 1) :
    Nonempty (Y₁ ≅ Y₂) := by
  let := c
  let := V.coaction
  let _ : AddCommGroup (TauCeti.Comodule.Hom ℂ A T V.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨b, hb, _⟩ := finrank_eq_one_iff'.mp hm
  obtain ⟨t, ht⟩ : ∃ t, b t ≠ 0 := by
    by_contra! h
    exact hb (TauCeti.Comodule.Hom.ext h)
  have ht₀ : t ≠ 0 := fun e ↦ ht (e.symm ▸ map_zero b.toLinearMap)
  obtain ⟨N, i, v, hi, _, hmin⟩ := V.exists_stable_submodule_generated_by_vector hA (b t)
  have quotient {Y : Representations.{u} P} (hY : Y.IsIrreducible)
      (hsub : Representations.IsSubquotient Y V)
      (hocc : letI := Y.coaction
        ∃ f : TauCeti.Comodule.Hom ℂ A T Y.V, f.toLinearMap ≠ 0) :
      ∃ p : N ⟶ Y, Function.Surjective (linearMap p) := by
    obtain ⟨S, j, q, hj, hq⟩ := hsub
    let := S.coaction
    let := Y.coaction
    obtain ⟨_, hj', hq'⟩ := compactHom_of_multiplicity_one hred j q hj hq c hocc hm
    obtain ⟨a, ha⟩ := hj' b
    let f := postcompose (U := T) (toComoduleHom (morphism_intertwines q)) a
    have hf : f.toLinearMap ≠ 0 := by
      intro e
      have hz : a = 0 := hq' ((show f = 0 from TauCeti.Comodule.Hom.ext fun u ↦
        LinearMap.congr_fun e u).trans (map_zero _).symm)
      exact hb (ha.symm.trans (by rw [hz, map_zero]))
    obtain ⟨k, _, hk⟩ := hmin S j (a t) hj (DFunLike.congr_fun ha t)
    refine ⟨k ≫ q, hY.surjective _ ?_⟩
    intro e
    apply ht₀
    apply simple_hom_injective c Y.coaction hs f hf
    refine Eq.trans ?_ (map_zero f.toLinearMap).symm
    change linearMap q (a t) = 0
    rw [← hk]
    exact LinearMap.congr_fun (congrArg linearMap e) v
  obtain ⟨p₁, hp₁⟩ := quotient hY₁ hsub₁ h₁
  obtain ⟨p₂, hp₂⟩ := quotient hY₂ hsub₂ h₂
  exact nonempty_iso_of_irreducible_quotients_of_compact_multiplicity_one
    p₁ p₂ hp₁ hp₂ hY₁ hY₂ hred c h₁ h₂
    (compactHom_of_multiplicity_one hred i p₁ hi hp₁ c h₁ hm).1.1

end ClassicalFPP.Representations
