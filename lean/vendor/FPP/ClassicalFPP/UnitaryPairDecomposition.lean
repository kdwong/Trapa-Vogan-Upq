import ClassicalFPP.AlgebraicHermitianScalarUniqueness
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.PairKernels
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Complete reducibility for unitarizable Harish–Chandra modules. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u
variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X Y Z : Representations.{u} P}

local notation "HomK" => TauCeti.Comodule.Hom ℂ A

/-- Finite multiplicity for every finite-dimensional compact source. -/
def CompactAdmissible (X : Representations.{u} P) : Prop :=
  ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (ρ : TauCeti.Comodule ℂ A T), letI := ρ; letI := X.coaction
    Module.Finite ℂ (HomK T X.V)

theorem CompactAdmissible.of_injective (hX : X.CompactAdmissible)
    (i : Y ⟶ X) (hi : Function.Injective (linearMap i)) : Y.CompactAdmissible := by
  intro T _ _ _ ρ
  let _ := ρ
  let _ := Y.coaction
  let _ := X.coaction
  let _ := hX T ρ
  let j := toComoduleHom (morphism_intertwines i)
  have hj : Function.Injective j := hi
  let _ : IsNoetherian ℂ (HomK T X.V) := comoduleHom_isNoetherian_of_finite
  exact Module.Finite.of_injective (postcompose j) (postcompose_injective j hj)

/-- An endomorphism is determined by its restrictions to finitely many
finite-dimensional compact modules containing enveloping-algebra generators. -/
theorem finite_endomorphisms_of_generators (hX : X.CompactAdmissible)
    (hg : letI := X.envelopingModule; Module.Finite (UniversalEnvelopingAlgebra ℂ g) X.V) :
    FiniteDimensional ℂ (X ⟶ X) := by
  classical
  let _ := X.coaction
  let _ := X.envelopingModule
  let _ : Module.Finite (UniversalEnvelopingAlgebra ℂ g) X.V := hg
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := UniversalEnvelopingAlgebra ℂ g) (M := X.V)
  choose V hV hmem using fun i ↦ TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := A) (x i)
  let _ (i : Fin n) : FiniteDimensional ℂ (V i) := hV i
  let _ (i : Fin n) : Module.Finite ℂ (HomK (V i) X.V) := hX (V i) (V i).instComodule
  let r : (X ⟶ X) →ₗ[ℂ] (∀ i, HomK (V i) X.V) :=
    { toFun := fun f i ↦ (toComoduleHom (morphism_intertwines f)).comp (V i).subtype
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : IsNoetherian ℂ (∀ i, HomK (V i) X.V) := by
    obtain ⟨_, f, hf⟩ := Module.Finite.exists_fin' ℂ (∀ i, HomK (V i) X.V)
    exact isNoetherian_of_surjective f (LinearMap.range_eq_top.mpr hf)
  apply Module.Finite.of_injective r
  intro f k he
  have e : envelopingLinearMap (morphism_intertwines f) =
      envelopingLinearMap (morphism_intertwines k) := by
    apply LinearMap.ext_on_range hx
    intro i
    exact DFunLike.congr_fun (congrFun he i) ⟨x i, hmem i⟩
  exact hom_ext (LinearMap.ext fun v ↦ LinearMap.congr_fun e v)

section Orthogonal

variable (γ : PairConjugation P) (hA : AlgebraicPointsSeparate A)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  {ι : Type u} [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ A)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : A))

include hA hP hD hfin h₀ in
/-- The adjoint of the inclusion, with respect to the restricted form,
is a retraction in the category of joint modules. -/
theorem exists_retraction_of_unitary (hu : X.IsUnitarizable γ) (hadm : X.CompactAdmissible)
    (i : Y ⟶ X) (hi : Function.Injective (linearMap i)) :
    ∃ p : X ⟶ Y, i ≫ p = 𝟙 Y := by
  obtain ⟨H, hH⟩ := hu
  have hpos (v : Y.V) (hv : v ≠ 0) : 0 < ((H.pullback i).toForm v v).re :=
    hH _ (fun h ↦ hv (hi (h.trans (map_zero _).symm)))
  have hnd : (H.pullback i).toForm.Nondegenerate := by
    constructor <;> intro v hv <;> by_contra hn <;>
      simpa only [hv v, Complex.zero_re, lt_self_iff_false] using hpos v hn
  let E := InvariantHermitianForm.dualIso_of_finiteMultiplicity Y γ hA hP D hD hfin i₀ h₀
    (H.pullback i) hnd (hadm.of_injective i hi)
  let j := H.toDualMorphism hA hP ≫ (restrictedHermitianDualFunctor γ hA hP).map i.op
  have hj : i ≫ j = E.hom := (H.toDualMorphism_pullback i hA hP).symm
  exact ⟨j ≫ E.inv, (Category.assoc i j E.inv).symm.trans
    ((congrArg (· ≫ E.inv) hj).trans E.hom_inv_id)⟩

end Orthogonal

/-- A finite decomposition with its projections and inclusions. -/
def HasFiniteIrreducibleSum (X : Representations.{u} P) : Prop :=
  ∃ (d : ℕ) (U : Fin d → Representations.{u} P) (b : Bicone U),
    Nonempty b.IsBilimit ∧ (∀ i, (U i).IsIrreducible) ∧ Nonempty (X ≅ b.pt)

/-- The direct sum of two modules with finite irreducible decompositions. -/
private theorem join_irreducible_sums (i : Y ⟶ X) (p : X ⟶ Y) (j : Z ⟶ X) (q : X ⟶ Z)
    (hip : i ≫ p = 𝟙 Y) (hjq : j ≫ q = 𝟙 Z) (hiq : i ≫ q = 0) (hjp : j ≫ p = 0)
    (ht : p ≫ i + q ≫ j = 𝟙 X)
    (hY : Y.HasFiniteIrreducibleSum) (hZ : Z.HasFiniteIrreducibleSum) :
    X.HasFiniteIrreducibleSum := by
  classical
  obtain ⟨m, U, a, ⟨ha⟩, hU, ⟨e⟩⟩ := hY
  obtain ⟨n, V, b, ⟨hb⟩, hV, ⟨f⟩⟩ := hZ
  let W := Sum.elim U V
  let c : Bicone W :=
    { pt := X
      π := fun t ↦ match t with
        | .inl k => p ≫ e.hom ≫ a.π k
        | .inr k => q ≫ f.hom ≫ b.π k
      ι := fun t ↦ match t with
        | .inl k => a.ι k ≫ e.inv ≫ i
        | .inr k => b.ι k ≫ f.inv ≫ j
      ι_π := by
        rintro (k|k) (l|l)
        · by_cases h : k = l
          · subst l; simp [Category.assoc, reassoc_of% hip, W] <;> rfl
          · simp [Category.assoc, reassoc_of% hip, h, W] <;> rfl
        · simp [Category.assoc, reassoc_of% hiq, W] <;> rfl
        · simp [Category.assoc, reassoc_of% hjp, W] <;> rfl
        · by_cases h : k = l
          · subst l; simp [Category.assoc, reassoc_of% hjq, W] <;> rfl
          · simp [Category.assoc, reassoc_of% hjq, h, W] <;> rfl }
  have hc : c.IsBilimit := by
    apply isBilimitOfTotal
    rw [Fintype.sum_sum_type]
    have h₁ := congrArg (fun z ↦ p ≫ e.hom ≫ z ≫ e.inv ≫ i) (IsBilimit.total ha)
    have h₂ := congrArg (fun z ↦ q ≫ f.hom ≫ z ≫ f.inv ≫ j) (IsBilimit.total hb)
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, Category.id_comp,
      Iso.hom_inv_id_assoc] at h₁ h₂
    simp only [c, Category.assoc]
    exact (congrArg₂ (· + ·) h₁ h₂).trans ht
  let σ := finSumFinEquiv (m := m) (n := n)
  refine ⟨m + n, W ∘ σ.symm, c.whisker σ.symm,
    ⟨(c.whiskerIsBilimitIff σ.symm).symm hc⟩, ?_, ⟨Iso.refl X⟩⟩
  intro t
  change (W (σ.symm t)).IsIrreducible
  cases σ.symm t with
  | inl k => exact hU k
  | inr k => exact hV k

/-- Extension by zero embeds the endomorphism space of a proper summand
as a proper linear subspace of the ambient endomorphism space. -/
private theorem end_rank_lt [FiniteDimensional ℂ (X ⟶ X)]
    (i : Y ⟶ X) (p : X ⟶ Y) (h : i ≫ p = 𝟙 Y) (hn : p ≫ i ≠ 𝟙 X) :
    FiniteDimensional ℂ (Y ⟶ Y) ∧ Module.finrank ℂ (Y ⟶ Y) < Module.finrank ℂ (X ⟶ X) := by
  let L := (Linear.leftComp ℂ X p).comp (Linear.rightComp ℂ Y i)
  have hL (f : Y ⟶ Y) : i ≫ L f ≫ p = f := by
    change i ≫ (p ≫ f ≫ i) ≫ p = f
    simp [Category.assoc, h, reassoc_of% h]
  have hi : Function.Injective L := fun f k e ↦
    (hL f).symm.trans ((congrArg (fun t ↦ i ≫ t ≫ p) e).trans (hL k))
  let _ := FiniteDimensional.of_injective L hi
  refine ⟨inferInstance, lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi) ?_⟩
  intro he
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi (𝟙 X)
  have hfi : f = 𝟙 Y := by simpa [hf, h] using (hL f).symm
  subst f
  change p ≫ 𝟙 Y ≫ i = 𝟙 X at hf
  exact hn (by simpa using hf)

/-- An admissible unitary module has a finite irreducible decomposition
as soon as its commuting algebra is finite-dimensional. -/
theorem finite_sum_of_retractions
    (hf : FiniteDimensional ℂ (X ⟶ X))
    (hs : ∀ {Y : Representations.{u} P} (i : Y ⟶ X), Function.Injective (linearMap i) →
      ∃ p : X ⟶ Y, i ≫ p = 𝟙 Y) : X.HasFiniteIrreducibleSum := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Representations.{u} P) (k : W ⟶ X), Function.Injective (linearMap k) →
      FiniteDimensional ℂ (W ⟶ W) → Module.finrank ℂ (W ⟶ W) = n → W.HasFiniteIrreducibleSum from
    h _ X (𝟙 X) Function.injective_id hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W k hk hW hdim
    rcases subsingleton_or_nontrivial W.V with hz | hne
    · let b : Bicone (fun _ : Fin 0 ↦ W) :=
        ⟨W, fun _ ↦ 𝟙 W, fun _ ↦ 𝟙 W, fun a ↦ Fin.elim0 a⟩
      refine ⟨0, _, b, ⟨isBilimitOfTotal b ?_⟩, fun a ↦ Fin.elim0 a, ⟨Iso.refl W⟩⟩
      exact hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    by_cases hirr : W.IsIrreducible
    · let b : Bicone (fun _ : Fin 1 ↦ W) :=
        ⟨W, fun _ ↦ 𝟙 W, fun _ ↦ 𝟙 W, by intro a a'; obtain rfl := Subsingleton.elim a a'; simp⟩
      exact ⟨1, _, b, ⟨isBilimitOfTotal b (by simp [b])⟩, fun _ ↦ hirr, ⟨Iso.refl W⟩⟩
    let _ := W.coaction
    have hsub : ∃ T : W.StableSubmodule, T.carrier ≠ ⊥ ∧ T.carrier ≠ ⊤ := by
      by_contra! ht
      apply hirr
      exact ⟨hne, fun T hT ↦ or_iff_not_imp_left.mpr (ht ⟨T, hT⟩)⟩
    obtain ⟨T, hb, ht⟩ := hsub
    let i : T.asGK ⟶ W := ofMap T.inclusion T.inclusion_intertwines
    have hi : Function.Injective (linearMap i) := Subtype.val_injective
    obtain ⟨r, hr⟩ := hs (i ≫ k) (hk.comp hi)
    let p := k ≫ r
    have hip : i ≫ p = 𝟙 _ := (Category.assoc i k r).symm.trans hr
    have hproper : p ≫ i ≠ 𝟙 W := by
      intro he
      apply ht
      apply top_unique
      intro w _
      have hx : linearMap i (linearMap p w) = w := LinearMap.congr_fun (congrArg linearMap he) w
      exact hx ▸ (show linearMap i (linearMap p w) ∈ T.carrier from (linearMap p w).property)
    let j := kernelInclusion p
    have hj := kernelInclusion_injective p
    have hjp : j ≫ p = 0 := kernelInclusion_comp p
    obtain ⟨q, hq⟩ := KernelFork.IsLimit.lift' (kernelInclusion_isLimit p) (𝟙 W - p ≫ i)
      (by simp [Preadditive.sub_comp, hip])
    change q ≫ j = 𝟙 W - p ≫ i at hq
    let _ : Mono j := mono_of_injective j hj
    have hjq : j ≫ q = 𝟙 _ := by
      apply (cancel_mono j).mp
      rw [Category.assoc, hq, Preadditive.comp_sub, ← Category.assoc, hjp]
      simp
    have hiq : i ≫ q = 0 := by
      apply (cancel_mono j).mp
      rw [Category.assoc, hq, Preadditive.comp_sub, ← Category.assoc, hip]
      simp
    have hproper' : q ≫ j ≠ 𝟙 W := by
      intro he
      have hz : i = 0 := by
        calc
          i = i ≫ q ≫ j := by rw [he, Category.comp_id]
          _ = 0 := by rw [← Category.assoc, hiq, zero_comp]
      apply hb
      apply le_bot_iff.mp
      intro w hw
      exact TauCeti.Subcomodule.mem_bot.mpr
        (LinearMap.congr_fun (congrArg linearMap hz) (⟨w, hw⟩ : T.asGK.V))
    obtain ⟨f₁, d₁⟩ := end_rank_lt i p hip hproper
    obtain ⟨f₂, d₂⟩ := end_rank_lt j q hjq hproper'
    exact join_irreducible_sums i p j q hip hjq hiq hjp (by rw [hq]; abel)
      (ih _ (d₁.trans_eq hdim) _ (i ≫ k) (hk.comp hi) f₁ rfl)
      (ih _ (d₂.trans_eq hdim) _ (j ≫ k) (hk.comp hj) f₂ rfl)

theorem finite_irreducible_sum_of_unitary
    (γ : PairConjugation P) (hA : AlgebraicPointsSeparate A)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    {ι : Type u} [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ A)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : A))
    (hX : X.IsHarishChandra) (hu : X.IsUnitarizable γ) : X.HasFiniteIrreducibleSum := by
  have ha : X.CompactAdmissible := X.finite_compactHom hX
  exact finite_sum_of_retractions (finite_endomorphisms_of_generators ha
    (X.isHarishChandra_iff.mp hX).1)
    (fun i hi ↦ exists_retraction_of_unitary γ hA hP D hD hfin i₀ h₀ hu ha i hi)

end ClassicalFPP.Representations
