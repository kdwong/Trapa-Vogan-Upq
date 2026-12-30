import ClassicalFPP.PairProducts
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP.Representations

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

theorem categoricalInjective {X : Representations.{u} P} (h : X.IsInjective) :
    CategoryTheory.Injective X where
  factors f i _ := by
    obtain ⟨F, hF, e⟩ := h _ _ (linearMap i) (linearMap f) (morphism_intertwines i)
      (injective_of_mono i) (morphism_intertwines f)
    exact ⟨ofMap F hF, hom_ext e⟩

theorem isInjective_of_categoricalInjective {I : Representations.{u} P} [CategoryTheory.Injective I] :
    I.IsInjective := by
  intro X Y i f hi hinj hf
  let m : X ⟶ Y := ofMap i hi
  let a : X ⟶ I := ofMap f hf
  letI : Mono m := mono_of_injective m hinj
  let F := CategoryTheory.Injective.factorThru a m
  exact ⟨linearMap F, morphism_intertwines F,
    congrArg (fun k : X ⟶ I ↦ linearMap k) (CategoryTheory.Injective.comp_factorThru a m)⟩

/-- Categorical exactness of joint modules is equality of the underlying image and kernel. -/
theorem shortComplex_exact_iff_range (S : ShortComplex (Representations.{u} P)) :
    S.Exact ↔ LinearMap.range (linearMap S.f) = LinearMap.ker (linearMap S.g) := by
  let K := kernelInclusion S.g
  let hK := kernelInclusion_isLimit S.g
  let l := hK.lift (KernelFork.ofι S.f S.zero)
  have hl : l ≫ K = S.f := hK.fac _ WalkingParallelPair.zero
  have hval (w : S.X₁.V) : (linearMap K) ((linearMap l) w) = (linearMap S.f) w :=
    LinearMap.congr_fun (congrArg linearMap hl) w
  let H : S.LeftHomologyData :=
    ⟨_, _, K, cokernelProjection l, kernelInclusion_comp S.g, hK,
      comp_cokernelProjection l, cokernelProjection_isColimit l⟩
  refine H.exact_iff_epi_f'.trans ?_
  constructor
  · intro h
    let _ : Epi l := h
    apply le_antisymm (LinearMap.range_le_ker_iff.mpr (congrArg linearMap S.zero))
    change LinearMap.ker (linearMap S.g) ≤ LinearMap.range (linearMap S.f)
    rw [← range_kernelInclusion S.g]
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := surjective_of_epi l v
    exact ⟨w, (hval w).symm.trans (congrArg (linearMap K) hw)⟩
  · intro h
    apply epi_of_surjective
    intro v
    have hv : (linearMap K) v ∈ LinearMap.range (linearMap S.f) := by
      rw [h, ← range_kernelInclusion S.g]
      exact LinearMap.mem_range_self _ v
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, (kernelInclusion_injective S.g) ((hval w).trans hw)⟩

/-- Equality of the underlying linear image and kernel gives categorical exactness. -/
theorem shortComplex_exact_of_range (S : ShortComplex (Representations.{u} P))
    (h : LinearMap.range (linearMap S.f) = LinearMap.ker (linearMap S.g)) : S.Exact :=
  (shortComplex_exact_iff_range S).2 h

namespace Cochain

variable (J : Cochain.{u} P)

/-- The ordinary categorical cochain complex associated to a pair-module cochain. -/
abbrev toCategorical : CochainComplex (Representations.{u} P) ℕ :=
  CochainComplex.of J.term (fun n ↦ ofMap (J.d n) (J.intertwines n))
    (fun n ↦ hom_ext (J.square_zero n))

@[simp] theorem toCategorical_d (n : ℕ) :
    J.toCategorical.d n (n + 1) = ofMap (J.d n) (J.intertwines n) := by
  simp only [toCategorical, CochainComplex.of_d]

private theorem range_incoming (n : ℕ) :
    LinearMap.range (linearMap ((J.toCategorical.sc' n.pred n (n + 1)).f)) = J.boundaries n := by
  cases n with
  | zero =>
    have h : J.toCategorical.d 0 0 = 0 := HomologicalComplex.shape _ _ _ (by decide)
    change LinearMap.range (linearMap (J.toCategorical.d 0 0)) = ⊥
    rw [h, linearMap_zero, LinearMap.range_zero]
  | succ n =>
    change LinearMap.range (linearMap (J.toCategorical.d n (n + 1))) = LinearMap.range (J.d n)
    rw [toCategorical_d]
    rfl

end Cochain

/-- An exact algebraic pair resolution is an injective resolution in Mathlib's abelian-category sense. -/
def InjectiveResolution.toCategorical {X : Representations.{u} P} (I : InjectiveResolution X) :
    CategoryTheory.InjectiveResolution X := by
  let C := I.toCochain.toCategorical
  let a := ofMap I.augmentation I.augmentation_intertwines
  have ha : a ≫ C.d 0 1 = 0 := by
    apply hom_ext
    change (linearMap (I.toCochain.toCategorical.d 0 1)).comp I.augmentation = 0
    rw [Cochain.toCategorical_d, ← LinearMap.range_le_ker_iff]
    exact I.exact_zero.le
  let e := (CochainComplex.fromSingle₀Equiv C X).symm ⟨a, ha⟩
  refine ⟨C, fun n ↦ categoricalInjective (I.injective n), e, ⟨fun n ↦ ?_⟩⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · have hExact : (ShortComplex.mk a (C.d 0 1) ha).Exact := by
        apply shortComplex_exact_of_range
        change LinearMap.range I.augmentation =
          LinearMap.ker (linearMap (I.toCochain.toCategorical.d 0 1))
        rw [Cochain.toCategorical_d]
        exact I.exact_zero
      refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
        ⟨hExact, mono_of_injective a I.augmentation_injective⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change (𝟙 (((CochainComplex.single₀ (Representations P)).obj X).X 0)) ≫ e.f 0 =
            a ≫ 𝟙 (I.term 0)
          rw [Category.id_comp, Category.comp_id]
          simp [e, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero])
        (by
          change (𝟙 (C.X 0)) ≫ C.d 0 1 = C.d 0 1 ≫ 𝟙 (C.X 1)
          rw [Category.id_comp, Category.comp_id])
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
      apply shortComplex_exact_of_range
      change LinearMap.range (linearMap (I.toCochain.toCategorical.d n (n + 1))) =
        LinearMap.ker (linearMap (I.toCochain.toCategorical.d (n + 1) (n + 2)))
      rw [Cochain.toCategorical_d, Cochain.toCategorical_d]
      exact I.exact_succ n
    · exact CochainComplex.exactAt_succ_single_obj X n

private def shortComplexHomologyIso (S : ShortComplex (Representations.{u} P)) {Z H : Representations.{u} P}
    (i : Z ⟶ S.X₂) (p : Z ⟶ H) (hi : Function.Injective (linearMap i))
    (hir : LinearMap.range (linearMap i) = LinearMap.ker (linearMap S.g))
    (hp : Function.Surjective (linearMap p))
    (hpk : LinearMap.ker (linearMap p) = (LinearMap.range (linearMap S.f)).comap (linearMap i)) :
    H ≅ S.homology := by
  have wi : i ≫ S.g = 0 := hom_ext (LinearMap.range_le_ker_iff.mp hir.le)
  let hK := isLimitKernelOfRange S.g i wi hi hir
  let l := hK.lift (KernelFork.ofι S.f S.zero)
  have hl : l ≫ i = S.f := hK.fac _ WalkingParallelPair.zero
  have hval (v : S.X₁.V) : (linearMap i) ((linearMap l) v) = (linearMap S.f) v :=
    LinearMap.congr_fun (congrArg linearMap hl) v
  have hk : LinearMap.ker (linearMap p) = LinearMap.range (linearMap l) := by
    rw [hpk]
    ext v
    change ((∃ w, (linearMap S.f) w = (linearMap i) v) ↔ ∃ w, (linearMap l) w = v)
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, hi ((hval w).trans hw)⟩,
      fun ⟨w, hw⟩ ↦ ⟨w, (hval w).symm.trans (congrArg (linearMap i) hw)⟩⟩
  have wp : l ≫ p = 0 := hom_ext (LinearMap.range_le_ker_iff.mp hk.ge)
  let D : S.LeftHomologyData := ⟨Z, H, i, p, wi, hK, wp, isColimitCokernelOfKer l p wp hp hk⟩
  exact D.homologyIso.symm

/-- The relational algebraic cohomology agrees with categorical homology. -/
theorem Cochain.nonempty_iso_of_isCohomology (J : Cochain.{u} P) {n : ℕ} {X : Representations.{u} P}
    (h : J.IsCohomology n X) : Nonempty (X ≅ J.toCategorical.homology n) := by
  obtain ⟨Z, i, p, hi, hp, hinj, hir, hsurj, hpk⟩ := h
  let S := J.toCategorical.sc' n.pred n (n + 1)
  have he : (linearMap S.g) = J.d n := by
    change (linearMap (J.toCategorical.d n (n + 1))) = J.d n
    rw [toCategorical_d]
    rfl
  let E := shortComplexHomologyIso S (ofMap i hi) (ofMap p hp) hinj
    (by rwa [he]) hsurj (by rwa [J.range_incoming])
  exact ⟨E ≪≫ (J.toCategorical.homologyIsoSc' n.pred n (n + 1) (by cases n <;> simp) (by simp)).symm⟩

end ClassicalFPP.Representations
