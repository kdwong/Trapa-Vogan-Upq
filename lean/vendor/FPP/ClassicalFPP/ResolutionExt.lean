import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import ClassicalFPP.ResolutionExtExactFunctor

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP

universe u v t

variable {R : Type t} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasExt.{v} C] {X Y : C}

private def homologyIsoOfExact (S : ShortComplex (ModuleCat.{v} R)) {E : Type v}
    [AddCommGroup E] [Module R E] (f : LinearMap.ker S.g.hom →ₗ[R] E)
    (h : Function.Exact S.moduleCatToCycles f) (hs : Function.Surjective f) :
    S.homology ≅ ModuleCat.of R E :=
  S.moduleCatHomologyIso ≪≫
    ((Submodule.quotEquivOfEq _ _ h.linearMap_ker_eq.symm).trans
      (f.quotKerEquivOfSurjective hs)).toModuleIso


private theorem homologyIsoOfExact_onCycles (S : ShortComplex (ModuleCat.{v} R)) {E : Type v}
    [AddCommGroup E] [Module R E] (f : LinearMap.ker S.g.hom →ₗ[R] E)
    (h : Function.Exact S.moduleCatToCycles f) (hs : Function.Surjective f)
    (z : S.cycles) :
    (homologyIsoOfExact S f h hs).hom (S.homologyπ z) = f (S.moduleCatCyclesIso.hom z) := by
  let q := (Submodule.quotEquivOfEq (LinearMap.range S.moduleCatToCycles) (LinearMap.ker f)
    h.linearMap_ker_eq.symm).trans (f.quotKerEquivOfSurjective hs)
  change q (S.moduleCatHomologyIso.hom (S.homologyπ z)) = _
  have hz := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.π_moduleCatCyclesIso_hom) z
  change S.moduleCatHomologyIso.hom (S.homologyπ z) =
    (LinearMap.range S.moduleCatToCycles).mkQ (S.moduleCatCyclesIso.hom z) at hz
  rw [hz]
  rfl


section Representatives

variable (K : CochainComplex (ModuleCat.{v} R) ℕ) (i j k : ℕ)
  (hi : (ComplexShape.up ℕ).prev j = i) (hk : (ComplexShape.up ℕ).next j = k)

private def cycleClass :
    ModuleCat.of R (LinearMap.ker (K.d j k).hom) ⟶ K.homology j :=
  (K.sc' i j k).moduleCatCyclesIso.inv ≫ (K.sc' i j k).homologyπ ≫
    (K.homologyIsoSc' i j k hi hk).inv

private theorem cycleClass_surjective :
    Function.Surjective (cycleClass K i j k hi hk) := by
  let S := K.sc' i j k
  let e := K.homologyIsoSc' i j k hi hk
  change Function.Surjective (e.inv ∘ S.homologyπ ∘ S.moduleCatCyclesIso.inv)
  exact ((ModuleCat.epi_iff_surjective e.inv).mp inferInstance).comp
    (((ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance).comp
      ((ModuleCat.epi_iff_surjective S.moduleCatCyclesIso.inv).mp inferInstance))

variable {K} {L : CochainComplex (ModuleCat.{v} R) ℕ} (φ : K ⟶ L)

private abbrev extShortMap : K.sc' i j k ⟶ L.sc' i j k :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R) (ComplexShape.up ℕ) i j k).map φ

local notation "α" => extShortMap i j k φ

private def cycleRepresentativeMap :
    ModuleCat.of R (LinearMap.ker (K.d j k).hom) ⟶
      ModuleCat.of R (LinearMap.ker (L.d j k).hom) :=
  (K.sc' i j k).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap (α) ≫
    (L.sc' i j k).moduleCatCyclesIso.hom

private theorem cycleRepresentativeMap_val (z : LinearMap.ker (K.d j k).hom) :
    (cycleRepresentativeMap i j k φ z).val = φ.f j z.val := by
  let S := K.sc' i j k
  let S' := L.sc' i j k
  have h : cycleRepresentativeMap i j k φ ≫ S'.moduleCatLeftHomologyData.i =
      S.moduleCatLeftHomologyData.i ≫ φ.f j := by
    change S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap (α) ≫
        (S'.moduleCatCyclesIso.hom ≫ S'.moduleCatLeftHomologyData.i) =
      S.moduleCatLeftHomologyData.i ≫ φ.f j
    rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
      ← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z

private theorem cycleClass_naturality :
    cycleRepresentativeMap i j k φ ≫ cycleClass L i j k hi hk =
      cycleClass K i j k hi hk ≫ HomologicalComplex.homologyMap φ j := by
  subst i
  subst k
  let S := K.sc j
  let S' := L.sc j
  let δ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) (ComplexShape.up ℕ) j).map φ
  let e := K.homologyIsoSc' _ j _ rfl rfl
  let e' := L.homologyIsoSc' _ j _ rfl rfl
  change (S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap δ ≫ S'.moduleCatCyclesIso.hom) ≫
        S'.moduleCatCyclesIso.inv ≫ S'.homologyπ ≫ e'.inv =
      (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ e.inv) ≫ ShortComplex.homologyMap δ
  simp only [Category.assoc, Iso.hom_inv_id_assoc, e, e',
    HomologicalComplex.homologyIsoSc'_eq_refl, Iso.refl_inv]
  exact congrArg (S.moduleCatCyclesIso.inv ≫ ·) (ShortComplex.homologyπ_naturality δ).symm

variable (K)

private theorem homologyIsoOfExact_cycleClass {E : Type v} [AddCommGroup E] [Module R E]
    (f : LinearMap.ker (K.d j k).hom →ₗ[R] E)
    (h : Function.Exact (K.sc' i j k).moduleCatToCycles f) (hs : Function.Surjective f)
    (z : LinearMap.ker (K.d j k).hom) :
    (K.homologyIsoSc' i j k hi hk ≪≫ homologyIsoOfExact (K.sc' i j k) f h hs).hom
        (cycleClass K i j k hi hk z) = f z := by
  let S := K.sc' i j k
  let e := K.homologyIsoSc' i j k hi hk
  have he : cycleClass K i j k hi hk ≫ e.hom = S.moduleCatCyclesIso.inv ≫ S.homologyπ := by
    change (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ e.inv) ≫ e.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hS : S.moduleCatCyclesIso.hom (S.moduleCatCyclesIso.inv z) = z :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso.inv_hom_id) z
  change (homologyIsoOfExact S f h hs).hom ((cycleClass K i j k hi hk ≫ e.hom) z) = f z
  rw [he]
  exact (homologyIsoOfExact_onCycles S f h hs (S.moduleCatCyclesIso.inv z)).trans (congrArg f hS)

end Representatives

local notation "ExtR" => CategoryTheory.Abelian.Ext

/-- Computing positive Ext by precomposition with the differentials of a projective resolution. -/
private def projectiveHomologyIsoExtSucc (P : ProjectiveResolution X) (Y : C) (n : ℕ) :
    (P.complex.linearYonedaObj R Y).homology (n + 1) ≅ ModuleCat.of R (ExtR X Y (n + 1)) := by
  let K := P.complex.linearYonedaObj R Y
  let S := K.sc' n (n + 1) (n + 2)
  have hin (f : P.complex.X n ⟶ Y) : S.f f = P.complex.d (n + 1) n ≫ f := by
    change K.d n (n + 1) f = _
    rw [ChainComplex.linearYonedaObj_d]
    rfl
  have hout (f : P.complex.X (n + 1) ⟶ Y) : S.g f = P.complex.d (n + 2) (n + 1) ≫ f := by
    change K.d (n + 1) (n + 2) f = _
    rw [ChainComplex.linearYonedaObj_d]
    rfl
  let Z := LinearMap.ker S.g.hom
  have hz (z : Z) : P.complex.d (n + 2) (n + 1) ≫ z.val = 0 :=
    (hout z.val).symm.trans z.property
  let L : Z →ₗ[R] ExtR X Y (n + 1) :=
    { toFun := fun z ↦ P.extMk z.val (n + 2) rfl (hz z)
      map_add' := fun z z' ↦ (P.add_extMk z.val z'.val _ rfl (hz z) (hz z')).symm
      map_smul' := by
        intro r z
        let f : P.complex.X (n + 1) ⟶ Y := z.val
        have hf : P.complex.d (n + 2) (n + 1) ≫ f = 0 := hz z
        change P.extMk (r • f) (n + 2) rfl (hz (r • z)) = r • P.extMk f (n + 2) rfl hf
        rw [Abelian.Ext.smul_eq_comp_mk₀, P.extMk_comp_mk₀ f (n + 2) rfl hf]
        simp }
  refine K.homologyIsoSc' n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
    (CochainComplex.next ℕ (n + 1)) ≪≫ homologyIsoOfExact S L ?_ ?_
  · intro z
    change P.extMk z.val (n + 2) rfl (hz z) = 0 ↔ ∃ f, S.moduleCatToCycles f = z
    rw [P.extMk_eq_zero_iff _ _ rfl (hz z) n rfl]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, Subtype.ext ((hin f).trans hf)⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, (hin f).symm.trans (congrArg Subtype.val hf)⟩
  · intro e
    obtain ⟨f, hf, he⟩ := P.extMk_surjective e (n + 2) rfl
    exact ⟨⟨f, (hout f).trans hf⟩, he⟩

/-- Computing positive Ext by postcomposition with the differentials of an injective resolution. -/
private def injectiveHomologyIsoExtSucc (I : InjectiveResolution Y) (X : C) (n : ℕ) :
    (((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex (.up ℕ) |>.obj I.cocomplex
      |>.homology (n + 1)) ≅ ModuleCat.of R (ExtR X Y (n + 1)) := by
  let K := (((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let S := K.sc' n (n + 1) (n + 2)
  let Z := LinearMap.ker S.g.hom
  have hz (z : Z) : z.val ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := z.property
  let L : Z →ₗ[R] ExtR X Y (n + 1) :=
    { toFun := fun z ↦ I.extMk z.val (n + 2) rfl (hz z)
      map_add' := fun z z' ↦ (I.add_extMk z.val z'.val _ rfl (hz z) (hz z')).symm
      map_smul' := by
        intro r z
        let f : X ⟶ I.cocomplex.X (n + 1) := z.val
        have hf : f ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := hz z
        have h : r • I.extMk f (n + 2) rfl hf =
            (Abelian.Ext.mk₀ (r • 𝟙 X)).comp (I.extMk f (n + 2) rfl hf) (zero_add _) := by
          simp [Abelian.Ext.mk₀_smul]
        change I.extMk (r • f) (n + 2) rfl (hz (r • z)) = r • I.extMk f (n + 2) rfl hf
        rw [h, I.mk₀_comp_extMk f (n + 2) rfl hf]
        simp }
  refine K.homologyIsoSc' n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
    (CochainComplex.next ℕ (n + 1)) ≪≫ homologyIsoOfExact S L ?_ ?_
  · intro z
    let f : X ⟶ I.cocomplex.X (n + 1) := z.val
    have hf : f ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := hz z
    change I.extMk f (n + 2) rfl hf = 0 ↔ ∃ g, S.moduleCatToCycles g = z
    rw [I.extMk_eq_zero_iff f (n + 2) rfl hf n rfl]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, congrArg Subtype.val hg⟩
  · intro e
    obtain ⟨f, hf, he⟩ := I.extMk_surjective e (n + 2) rfl
    exact ⟨⟨f, hf⟩, he⟩

private def homologyZeroIso (K : CochainComplex (ModuleCat.{v} R) ℕ) :
    K.homology 0 ≅ ModuleCat.of R (LinearMap.ker (K.d 0 1).hom) := by
  let S := K.sc' 0 0 1
  letI := S.isIso_homologyπ (show K.d 0 0 = 0 from K.shape _ _ (by simp))
  exact K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) ≪≫
    (asIso S.homologyπ).symm ≪≫ S.moduleCatCyclesIso


private theorem homologyZeroIso_cycleClass (K : CochainComplex (ModuleCat.{v} R) ℕ)
    (z : LinearMap.ker (K.d 0 1).hom) :
    (homologyZeroIso K).hom
      (cycleClass K 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) z) = z := by
  let S := K.sc' 0 0 1
  let _ := S.isIso_homologyπ (show K.d 0 0 = 0 from K.shape _ _ (by simp))
  let π := asIso S.homologyπ
  let e := K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
  have h : cycleClass K 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) ≫
      (homologyZeroIso K).hom = 𝟙 _ := by
    change (S.moduleCatCyclesIso.inv ≫ π.hom ≫ e.inv) ≫
      e.hom ≫ π.inv ≫ S.moduleCatCyclesIso.hom = 𝟙 _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z

private theorem homologyZeroExt_onCycle (K : CochainComplex (ModuleCat.{v} R) ℕ)
    (e : (X ⟶ Y) ≃ₗ[R] LinearMap.ker (K.d 0 1).hom)
    (f : X ⟶ Y) (z : LinearMap.ker (K.d 0 1).hom) (h : e f = z) :
    (homologyZeroIso K ≪≫ (e.symm.trans (Abelian.Ext.linearEquiv₀ (R := R)).symm).toModuleIso).hom
      (cycleClass K 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) z) =
    Abelian.Ext.mk₀ f := by
  change Abelian.Ext.mk₀ (e.symm ((homologyZeroIso K).hom
    (cycleClass K 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) z))) = _
  rw [homologyZeroIso_cycleClass, ← h, LinearEquiv.symm_apply_apply]

/-- Computing Ext by precomposition with the differentials of a projective resolution. -/
def projectiveHomologyIsoExt (P : ProjectiveResolution X) (Y : C) (n : ℕ) :
    (P.complex.linearYonedaObj R Y).homology n ≅ ModuleCat.of R (ExtR X Y n) := by
  cases n with
  | succ n => exact projectiveHomologyIsoExtSucc P Y n
  | zero =>
    let K := P.complex.linearYonedaObj R Y
    let Z := LinearMap.ker (K.d 0 1).hom
    have hd (f : P.complex.X 0 ⟶ Y) : K.d 0 1 f = P.complex.d 1 0 ≫ f := by
      rw [ChainComplex.linearYonedaObj_d]
      rfl
    let π : P.complex.X 0 ⟶ X := P.π.f 0
    letI : Epi π := inferInstanceAs (Epi (P.π.f 0))
    have hπ : P.complex.d 1 0 ≫ π = 0 := P.complex_d_comp_π_f_zero
    let L : (X ⟶ Y) →ₗ[R] Z :=
      { toFun := fun f ↦ ⟨π ≫ f, by
          change (K.d 0 1) _ = 0
          rw [hd, ← Category.assoc, hπ, zero_comp]
          rfl⟩
        map_add' := fun f g ↦ Subtype.ext (Preadditive.comp_add _ _ _ _ f g)
        map_smul' := fun r f ↦ Subtype.ext (Linear.comp_smul _ _ _ _ _ _) }
    have he : Function.Bijective L := by
      refine ⟨fun f g hf ↦ (cancel_epi π).mp (congrArg Subtype.val hf), ?_⟩
      intro f
      have hf : P.complex.d 1 0 ≫ f.val = 0 := (hd f.val).symm.trans f.property
      obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' P.isColimitCokernelCofork f.val hf
      exact ⟨g, Subtype.ext hg⟩
    exact homologyZeroIso K ≪≫
      ((LinearEquiv.ofBijective L he).symm.trans (Abelian.Ext.linearEquiv₀ (R := R)).symm).toModuleIso

/-- Computing Ext by postcomposition with the differentials of an injective resolution. -/
def injectiveHomologyIsoExt (I : InjectiveResolution Y) (X : C) (n : ℕ) :
    (((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex (.up ℕ) |>.obj I.cocomplex
      |>.homology n) ≅ ModuleCat.of R (ExtR X Y n) := by
  cases n with
  | succ n => exact injectiveHomologyIsoExtSucc I X n
  | zero =>
    let K := (((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
    let Z := LinearMap.ker (K.d 0 1).hom
    let ι : Y ⟶ I.cocomplex.X 0 := I.ι.f 0
    letI : Mono ι := inferInstanceAs (Mono (I.ι.f 0))
    have hι : ι ≫ I.cocomplex.d 0 1 = 0 := I.ι_f_zero_comp_complex_d
    let L : (X ⟶ Y) →ₗ[R] Z :=
      { toFun := fun f ↦ ⟨f ≫ ι, by
          change (f ≫ ι) ≫ I.cocomplex.d 0 1 = 0
          rw [Category.assoc, hι, comp_zero]⟩
        map_add' := fun f g ↦ Subtype.ext (Preadditive.add_comp _ _ _ f g _)
        map_smul' := fun r f ↦ Subtype.ext (Linear.smul_comp _ _ _ _ _ _) }
    have he : Function.Bijective L := by
      refine ⟨fun f g hf ↦ (cancel_mono ι).mp (congrArg Subtype.val hf), ?_⟩
      intro f
      have hf : f.val ≫ I.cocomplex.d 0 1 = 0 := f.property
      obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' I.isLimitKernelFork f.val hf
      exact ⟨g, Subtype.ext hg⟩
    exact homologyZeroIso K ≪≫
      ((LinearEquiv.ofBijective L he).symm.trans (Abelian.Ext.linearEquiv₀ (R := R)).symm).toModuleIso


abbrev injectiveExtCochains (I : InjectiveResolution Y) (X : C) :
    CochainComplex (ModuleCat.{v} R) ℕ :=
  (((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

private theorem injectiveHomologyIsoExt_onSucc (I : InjectiveResolution Y) (X : C)
    (n : ℕ) (z : LinearMap.ker ((injectiveExtCochains (R := R) I X).d (n + 1) (n + 2)).hom) :
    (injectiveHomologyIsoExt I X (n + 1)).hom
      (cycleClass (injectiveExtCochains I X) n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
        (CochainComplex.next ℕ (n + 1)) z) =
    I.extMk z.val (n + 2) rfl z.property :=
  homologyIsoOfExact_cycleClass _ _ _ _ _ _ _ _ _ z

omit [HasExt.{v} C] in
private theorem projectiveCochain_isCycle (P : ProjectiveResolution X) (Y : C)
    (n : ℕ) (z : LinearMap.ker ((P.complex.linearYonedaObj R Y).d n (n + 1)).hom) :
    P.complex.d (n + 1) n ≫ z.val = 0 := by
  let f : P.complex.X n ⟶ Y := z.val
  have hd : (P.complex.linearYonedaObj R Y).d n (n + 1) f = P.complex.d (n + 1) n ≫ f := by
    rw [ChainComplex.linearYonedaObj_d]
    rfl
  exact hd.symm.trans z.property

private theorem projectiveHomologyIsoExt_onSucc (P : ProjectiveResolution X) (Y : C)
    (n : ℕ) (z : LinearMap.ker ((P.complex.linearYonedaObj R Y).d (n + 1) (n + 2)).hom) :
    (projectiveHomologyIsoExt P Y (n + 1)).hom
      (cycleClass (P.complex.linearYonedaObj R Y) n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
        (CochainComplex.next ℕ (n + 1)) z) =
    P.extMk z.val (n + 2) rfl (projectiveCochain_isCycle P Y (n + 1) z) :=
  homologyIsoOfExact_cycleClass _ _ _ _ _ _ _ _ _ z

private theorem injectiveHomologyIsoExt_onZero (I : InjectiveResolution Y) (X : C)
    (f : X ⟶ Y) (z : LinearMap.ker ((injectiveExtCochains (R := R) I X).d 0 1).hom)
    (h : z.val = f ≫ I.ι.f 0) :
    (injectiveHomologyIsoExt I X 0).hom
      (cycleClass (injectiveExtCochains I X) 0 0 1 CochainComplex.prev_nat_zero
        (CochainComplex.next ℕ 0) z) =
    Abelian.Ext.mk₀ f := by
  refine homologyZeroExt_onCycle _ _ f z ?_
  exact Subtype.ext h.symm

private theorem projectiveHomologyIsoExt_onZero (P : ProjectiveResolution X) (Y : C)
    (f : X ⟶ Y) (z : LinearMap.ker ((P.complex.linearYonedaObj R Y).d 0 1).hom)
    (h : z.val = P.π.f 0 ≫ f) :
    (projectiveHomologyIsoExt P Y 0).hom
      (cycleClass (P.complex.linearYonedaObj R Y) 0 0 1 CochainComplex.prev_nat_zero
        (CochainComplex.next ℕ 0) z) =
    Abelian.Ext.mk₀ f := by
  refine homologyZeroExt_onCycle _ _ f z ?_
  exact Subtype.ext h.symm


variable {X' : C}

/-- Precomposition on Ext by a morphism of source objects. -/
def extPrecomposition (a : X ⟶ X') (Y : C) (n : ℕ) :
    ModuleCat.of R (ExtR X' Y n) ⟶ ModuleCat.of R (ExtR X Y n) :=
  ModuleCat.ofHom
    { toFun := fun x ↦ (Abelian.Ext.mk₀ a).comp x (zero_add n)
      map_add' := by intros; simp
      map_smul' := by intros; simp }

/-- Precomposition on the equivariant Hom complex of an injective resolution. -/
def injectiveExtCochainPrecomp (I : InjectiveResolution Y) (a : X ⟶ X') :
    injectiveExtCochains (R := R) I X' ⟶ injectiveExtCochains (R := R) I X :=
  (NatTrans.mapHomologicalComplex ((linearCoyoneda R C).map a.op)
    (ComplexShape.up ℕ)).app I.cocomplex

/-- A chain map acts contravariantly on the equivariant Hom complexes. -/
def linearYonedaObjPrecomp {J J' : ChainComplex C ℕ} (φ : J ⟶ J') (Y : C) :
    J'.linearYonedaObj R Y ⟶ J.linearYonedaObj R Y :=
  (HomologicalComplex.unopFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ)).map
    ((((linearYoneda R C).obj Y).rightOp.mapHomologicalComplex (ComplexShape.down ℕ)).map φ).op

private theorem homologyMap_eq_of_cycleClass
    {K L : CochainComplex (ModuleCat.{v} R) ℕ} {V W : ModuleCat.{v} R}
    (i j k : ℕ) (hi : (ComplexShape.up ℕ).prev j = i) (hk : (ComplexShape.up ℕ).next j = k)
    (φ : K ⟶ L) (e : K.homology j ≅ V) (e' : L.homology j ≅ W) (a : V ⟶ W)
    (h : ∀ z : LinearMap.ker (K.d j k).hom,
      e'.hom (cycleClass L i j k hi hk (cycleRepresentativeMap i j k φ z)) =
        a (e.hom (cycleClass K i j k hi hk z))) :
    HomologicalComplex.homologyMap φ j ≫ e'.hom = e.hom ≫ a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := cycleClass_surjective K i j k hi hk x
  have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cycleClass_naturality i j k hi hk φ)) z
  exact (congrArg (fun w ↦ e'.hom w) hc.symm).trans (h z)

private theorem extPrecomp_of_cycleClass {K L : CochainComplex (ModuleCat.{v} R) ℕ}
    (i j k : ℕ) (hi : (ComplexShape.up ℕ).prev j = i) (hk : (ComplexShape.up ℕ).next j = k)
    (φ : K ⟶ L) (e : K.homology j ≅ ModuleCat.of R (ExtR X' Y j))
    (e' : L.homology j ≅ ModuleCat.of R (ExtR X Y j)) (a : X ⟶ X')
    (h : ∀ z : LinearMap.ker (K.d j k).hom,
      e'.hom (cycleClass L i j k hi hk (cycleRepresentativeMap i j k φ z)) =
        extPrecomposition a Y j (e.hom (cycleClass K i j k hi hk z))) :
    HomologicalComplex.homologyMap φ j ≫ e'.hom = e.hom ≫ extPrecomposition a Y j :=
  homologyMap_eq_of_cycleClass i j k hi hk φ e e' (extPrecomposition a Y j) h

set_option maxHeartbeats 600000 in
/-- The injective-resolution computation of Ext commutes with precomposition. -/
theorem injectiveHomologyIsoExt_precomp (I : InjectiveResolution Y) (a : X ⟶ X') (n : ℕ) :
    HomologicalComplex.homologyMap (injectiveExtCochainPrecomp (R := R) I a) n ≫
      (injectiveHomologyIsoExt I X n).hom =
    (injectiveHomologyIsoExt I X' n).hom ≫ extPrecomposition a Y n := by
  let φ := injectiveExtCochainPrecomp (R := R) I a
  cases n with
  | zero =>
    refine extPrecomp_of_cycleClass 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
      φ _ _ a ?_
    intro z
    let z' := cycleRepresentativeMap 0 0 1 φ z
    have hz' : z'.val = a ≫ z.val := cycleRepresentativeMap_val 0 0 1 φ z
    have hz : z.val ≫ I.cocomplex.d 0 1 = 0 := z.property
    obtain ⟨w, hw⟩ := KernelFork.IsLimit.lift' I.isLimitKernelFork z.val hz
    change w ≫ I.ι.f 0 = z.val at hw
    have hw' : z'.val = (a ≫ w) ≫ I.ι.f 0 :=
      hz'.trans ((congrArg (a ≫ ·) hw.symm).trans (Category.assoc _ _ _).symm)
    rw [injectiveHomologyIsoExt_onZero I X (a ≫ w) z' hw',
      injectiveHomologyIsoExt_onZero I X' w z hw.symm]
    exact (Abelian.Ext.mk₀_comp_mk₀ a w).symm
  | succ n =>
    refine extPrecomp_of_cycleClass n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
      (CochainComplex.next ℕ (n + 1)) φ _ _ a ?_
    intro z
    let z' := cycleRepresentativeMap n (n + 1) (n + 2) φ z
    have hz' : z'.val = a ≫ z.val := cycleRepresentativeMap_val n (n + 1) (n + 2) φ z
    rw [injectiveHomologyIsoExt_onSucc I X n z', injectiveHomologyIsoExt_onSucc I X' n z]
    let Z := LinearMap.ker ((injectiveExtCochains (R := R) I X).d (n + 1) (n + 2)).hom
    let w : Z := ⟨a ≫ z.val, by rw [← hz']; exact z'.property⟩
    have hw : w = z' := Subtype.ext hz'.symm
    let e (q : Z) : ExtR X Y (n + 1) := I.extMk q.val (n + 2) rfl q.property
    have he : (Abelian.Ext.mk₀ a).comp (I.extMk z.val (n + 2) rfl z.property) (zero_add _) = e w :=
      I.mk₀_comp_extMk z.val (n + 2) rfl z.property a
    exact (he.trans (congrArg e hw)).symm

set_option maxHeartbeats 600000 in
/-- The projective-resolution computation of Ext commutes with a lift of the source morphism. -/
theorem projectiveHomologyIsoExt_precomp (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (a : X ⟶ X') (ψ : ProjectiveResolution.Hom P P' a) (Y : C) (n : ℕ) :
    HomologicalComplex.homologyMap (linearYonedaObjPrecomp (R := R) ψ.hom Y) n ≫
      (projectiveHomologyIsoExt P Y n).hom =
    (projectiveHomologyIsoExt P' Y n).hom ≫ extPrecomposition a Y n := by
  let φ := linearYonedaObjPrecomp (R := R) ψ.hom Y
  cases n with
  | zero =>
    refine extPrecomp_of_cycleClass 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
      φ _ _ a ?_
    intro z
    let z' := cycleRepresentativeMap 0 0 1 φ z
    have hz' : z'.val = ψ.hom.f 0 ≫ z.val := cycleRepresentativeMap_val 0 0 1 φ z
    obtain ⟨w, hw⟩ := CokernelCofork.IsColimit.desc' P'.isColimitCokernelCofork z.val
      (projectiveCochain_isCycle P' Y 0 z)
    change P'.π.f 0 ≫ w = z.val at hw
    have hψ : ψ.hom.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ a :=
      ψ.hom_f_zero_comp_π_f_zero.trans
        (congrArg (fun m : X ⟶ X' ↦ P.π.f 0 ≫ m) (ChainComplex.single₀_map_f_zero a))
    have hw' : z'.val = P.π.f 0 ≫ a ≫ w :=
      hz'.trans ((congrArg (ψ.hom.f 0 ≫ ·) hw.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ w) hψ).trans (Category.assoc _ _ _))))
    rw [projectiveHomologyIsoExt_onZero P Y (a ≫ w) z' hw',
      projectiveHomologyIsoExt_onZero P' Y w z hw.symm]
    exact (Abelian.Ext.mk₀_comp_mk₀ a w).symm
  | succ n =>
    refine extPrecomp_of_cycleClass n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
      (CochainComplex.next ℕ (n + 1)) φ _ _ a ?_
    intro z
    let z' := cycleRepresentativeMap n (n + 1) (n + 2) φ z
    have hz' : z'.val = ψ.hom.f (n + 1) ≫ z.val := cycleRepresentativeMap_val n (n + 1) (n + 2) φ z
    rw [projectiveHomologyIsoExt_onSucc P Y n z', projectiveHomologyIsoExt_onSucc P' Y n z]
    let Z := LinearMap.ker ((P.complex.linearYonedaObj R Y).d (n + 1) (n + 2)).hom
    let w : Z := ⟨ψ.hom.f (n + 1) ≫ z.val, by rw [← hz']; exact z'.property⟩
    have hw : w = z' := Subtype.ext hz'.symm
    let e (q : Z) : ExtR X Y (n + 1) :=
      P.extMk q.val (n + 2) rfl (projectiveCochain_isCycle P Y (n + 1) q)
    have hz := projectiveCochain_isCycle P' Y (n + 1) z
    have he : (Abelian.Ext.mk₀ a).comp (P'.extMk z.val (n + 2) rfl hz) (zero_add _) = e w :=
      P'.mk₀_comp_extMk z.val (n + 2) rfl hz ψ
    exact (he.trans (congrArg e hw)).symm

variable {Y' : C}

/-- Postcomposition on Ext by a morphism of coefficient objects. -/
def extPostcomposition (a : Y ⟶ Y') (X : C) (n : ℕ) :
    ModuleCat.of R (ExtR X Y n) ⟶ ModuleCat.of R (ExtR X Y' n) :=
  ModuleCat.ofHom
    { toFun := fun x ↦ x.comp (Abelian.Ext.mk₀ a) (add_zero n)
      map_add' := by intros; simp
      map_smul' := by intros; simp }

/-- Postcomposition on the equivariant Hom complex of a chain complex. -/
def linearYonedaObjPostcomp (J : ChainComplex C ℕ) (a : Y ⟶ Y') :
    J.linearYonedaObj R Y ⟶ J.linearYonedaObj R Y' :=
  (HomologicalComplex.unopFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ)).map
    ((NatTrans.mapHomologicalComplex ((linearYoneda R C).map a).rightOp
      (ComplexShape.down ℕ)).app J).op

/-- A morphism of injective resolutions acts on the complexes computing Ext. -/
def injectiveExtCochainPostcomp (I : InjectiveResolution Y) (I' : InjectiveResolution Y')
    (a : Y ⟶ Y') (ψ : InjectiveResolution.Hom I I' a) (X : C) :
    injectiveExtCochains (R := R) I X ⟶ injectiveExtCochains (R := R) I' X :=
  (((linearCoyoneda R C).obj (Opposite.op X)).mapHomologicalComplex (ComplexShape.up ℕ)).map ψ.hom

set_option maxHeartbeats 600000 in
/-- The projective-resolution computation of Ext is natural in the coefficient. -/
theorem projectiveHomologyIsoExt_postcomp (P : ProjectiveResolution X) (a : Y ⟶ Y') (n : ℕ) :
    HomologicalComplex.homologyMap (linearYonedaObjPostcomp (R := R) P.complex a) n ≫
      (projectiveHomologyIsoExt P Y' n).hom =
    (projectiveHomologyIsoExt P Y n).hom ≫ extPostcomposition a X n := by
  let φ := linearYonedaObjPostcomp (R := R) P.complex a
  cases n with
  | zero =>
    refine homologyMap_eq_of_cycleClass 0 0 1 CochainComplex.prev_nat_zero
      (CochainComplex.next ℕ 0) φ _ _ (extPostcomposition a X 0) ?_
    intro z
    let z' := cycleRepresentativeMap 0 0 1 φ z
    have hz' : z'.val = z.val ≫ a := cycleRepresentativeMap_val 0 0 1 φ z
    obtain ⟨w, hw⟩ := CokernelCofork.IsColimit.desc' P.isColimitCokernelCofork z.val
      (projectiveCochain_isCycle P Y 0 z)
    change P.π.f 0 ≫ w = z.val at hw
    have hw' : z'.val = P.π.f 0 ≫ (w ≫ a) :=
      hz'.trans ((congrArg (· ≫ a) hw.symm).trans (Category.assoc _ _ _))
    rw [projectiveHomologyIsoExt_onZero P Y' (w ≫ a) z' hw',
      projectiveHomologyIsoExt_onZero P Y w z hw.symm]
    exact (Abelian.Ext.mk₀_comp_mk₀ w a).symm
  | succ n =>
    refine homologyMap_eq_of_cycleClass n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
      (CochainComplex.next ℕ (n + 1)) φ _ _ (extPostcomposition a X (n + 1)) ?_
    intro z
    let z' := cycleRepresentativeMap n (n + 1) (n + 2) φ z
    have hz' : z'.val = z.val ≫ a := cycleRepresentativeMap_val n (n + 1) (n + 2) φ z
    rw [projectiveHomologyIsoExt_onSucc P Y' n z', projectiveHomologyIsoExt_onSucc P Y n z]
    let Z := LinearMap.ker ((P.complex.linearYonedaObj R Y').d (n + 1) (n + 2)).hom
    let w : Z := ⟨z.val ≫ a, by rw [← hz']; exact z'.property⟩
    have hw : w = z' := Subtype.ext hz'.symm
    let e (q : Z) : ExtR X Y' (n + 1) :=
      P.extMk q.val (n + 2) rfl (projectiveCochain_isCycle P Y' (n + 1) q)
    have he : (P.extMk z.val (n + 2) rfl (projectiveCochain_isCycle P Y (n + 1) z)).comp
        (Abelian.Ext.mk₀ a) (add_zero _) = e w :=
      P.extMk_comp_mk₀ z.val (n + 2) rfl (projectiveCochain_isCycle P Y (n + 1) z) a
    exact (he.trans (congrArg e hw)).symm

set_option maxHeartbeats 600000 in
/-- The injective-resolution computation of Ext commutes with a lift of a
morphism of coefficient objects. -/
theorem injectiveHomologyIsoExt_postcomp (I : InjectiveResolution Y)
    (I' : InjectiveResolution Y') (a : Y ⟶ Y') (ψ : InjectiveResolution.Hom I I' a)
    (X : C) (n : ℕ) :
    HomologicalComplex.homologyMap (injectiveExtCochainPostcomp (R := R) I I' a ψ X) n ≫
      (injectiveHomologyIsoExt I' X n).hom =
    (injectiveHomologyIsoExt I X n).hom ≫ extPostcomposition a X n := by
  let φ := injectiveExtCochainPostcomp (R := R) I I' a ψ X
  cases n with
  | zero =>
    refine homologyMap_eq_of_cycleClass 0 0 1 CochainComplex.prev_nat_zero
      (CochainComplex.next ℕ 0) φ _ _ (extPostcomposition a X 0) ?_
    intro z
    let z' := cycleRepresentativeMap 0 0 1 φ z
    have hz' : z'.val = z.val ≫ ψ.hom.f 0 := cycleRepresentativeMap_val 0 0 1 φ z
    have hz : z.val ≫ I.cocomplex.d 0 1 = 0 := z.property
    obtain ⟨w, hw⟩ := KernelFork.IsLimit.lift' I.isLimitKernelFork z.val hz
    change w ≫ I.ι.f 0 = z.val at hw
    have hψ : I.ι.f 0 ≫ ψ.hom.f 0 = a ≫ I'.ι.f 0 :=
      ψ.ι_f_zero_comp_hom_f_zero.trans
        (congrArg (fun b : Y ⟶ Y' ↦ b ≫ I'.ι.f 0) (CochainComplex.single₀_map_f_zero a))
    have hw' : z'.val = (w ≫ a) ≫ I'.ι.f 0 :=
      hz'.trans ((congrArg (fun b : X ⟶ I.cocomplex.X 0 ↦ b ≫ ψ.hom.f 0) hw.symm).trans
        ((Category.assoc w (I.ι.f 0) (ψ.hom.f 0)).trans
          ((congrArg (fun b : Y ⟶ I'.cocomplex.X 0 ↦ w ≫ b) hψ).trans
            (Category.assoc w a (I'.ι.f 0)).symm)))
    rw [injectiveHomologyIsoExt_onZero I' X (w ≫ a) z' hw',
      injectiveHomologyIsoExt_onZero I X w z hw.symm]
    exact (Abelian.Ext.mk₀_comp_mk₀ w a).symm
  | succ n =>
    refine homologyMap_eq_of_cycleClass n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
      (CochainComplex.next ℕ (n + 1)) φ _ _ (extPostcomposition a X (n + 1)) ?_
    intro z
    let z' := cycleRepresentativeMap n (n + 1) (n + 2) φ z
    have hz' : z'.val = z.val ≫ ψ.hom.f (n + 1) :=
      cycleRepresentativeMap_val n (n + 1) (n + 2) φ z
    rw [injectiveHomologyIsoExt_onSucc I' X n z', injectiveHomologyIsoExt_onSucc I X n z]
    let Z := LinearMap.ker ((injectiveExtCochains (R := R) I' X).d (n + 1) (n + 2)).hom
    let w : Z := ⟨z.val ≫ ψ.hom.f (n + 1), by rw [← hz']; exact z'.property⟩
    have hw : w = z' := Subtype.ext hz'.symm
    let e (q : Z) : ExtR X Y' (n + 1) := I'.extMk q.val (n + 2) rfl q.property
    have he : (I.extMk z.val (n + 2) rfl z.property).comp (Abelian.Ext.mk₀ a) (add_zero _) = e w :=
      I.extMk_comp_mk₀ z.val (n + 2) rfl z.property ψ
    exact (he.trans (congrArg e hw)).symm


section Adjunction

open Abelian

variable {D : Type*} [Category.{v} D] [Abelian D] [Linear R D] [HasExt.{v} D]
  {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G)
  [G.Additive] [G.Linear R] [G.PreservesHomology]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The Ext transposition associated to an exact right adjoint is the induced
map on Ext followed by precomposition with the adjunction unit. -/
def extAdjunctionMap (A : D) (Y : C) (n : ℕ) :
    ModuleCat.of R (Ext (F.obj A) Y n) ⟶ ModuleCat.of R (Ext A (G.obj Y) n) :=
  ModuleCat.ofHom (G.mapExtLinearMap R (F.obj A) Y n) ≫
    extPrecomposition (adj.unit.app A) (G.obj Y) n

section Injective

variable [G.PreservesInjectiveObjects] (I : InjectiveResolution Y) (A : D)

local notation "I₀" => RightDerived.mapInjectiveResolution G I
local notation "K" => injectiveExtCochains (R := R) I (F.obj A)
local notation "K₀" => injectiveExtCochains (R := R) (I₀) A

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transposition on an injective resolution computes the Ext transposition
defined by the exact right adjoint and the unit. -/
theorem injectiveHomologyIsoExt_adjunction (φ : (K) ⟶ (K₀))
    (hφ : ∀ (i : ℕ) (f : F.obj A ⟶ I.cocomplex.X i),
      φ.f i f = adj.homEquiv A (I.cocomplex.X i) f)
    (n : ℕ) :
    HomologicalComplex.homologyMap φ n ≫ (injectiveHomologyIsoExt (I₀) A n).hom =
      (injectiveHomologyIsoExt I (F.obj A) n).hom ≫ extAdjunctionMap (R := R) adj A Y n := by
  let _ := HasDerivedCategory.standard C
  let _ := HasDerivedCategory.standard D
  let u := adj.unit.app A
  cases n with
  | zero =>
    refine homologyMap_eq_of_cycleClass 0 0 1 CochainComplex.prev_nat_zero
      (CochainComplex.next ℕ 0) φ _ _ _ ?_
    intro z
    let z' := cycleRepresentativeMap 0 0 1 φ z
    have hz' : z'.val = u ≫ G.map z.val :=
      (cycleRepresentativeMap_val 0 0 1 φ z).trans
        ((hφ 0 z.val).trans (adj.homEquiv_unit A _ _))
    obtain ⟨w, hw⟩ := KernelFork.IsLimit.lift' I.isLimitKernelFork z.val z.property
    change w ≫ I.ι.f 0 = z.val at hw
    have hι := mapInjectiveResolution_coaugmentation_zero G I
    have hw' : z'.val = (u ≫ G.map w) ≫ (I₀).ι.f 0 := by
      rw [hz', ← hw, Functor.map_comp, hι, Category.assoc]
    rw [injectiveHomologyIsoExt_onZero (I₀) A (u ≫ G.map w) z' hw',
      injectiveHomologyIsoExt_onZero I (F.obj A) w z hw.symm]
    change Ext.mk₀ (u ≫ G.map w) =
      (Ext.mk₀ u).comp ((Ext.mk₀ w).mapExactFunctor G) (zero_add 0)
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  | succ n =>
    refine homologyMap_eq_of_cycleClass n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
      (CochainComplex.next ℕ (n + 1)) φ _ _ _ ?_
    intro z
    let z' := cycleRepresentativeMap n (n + 1) (n + 2) φ z
    have hz' : z'.val = u ≫ G.map z.val :=
      (cycleRepresentativeMap_val n (n + 1) (n + 2) φ z).trans
        ((hφ (n + 1) z.val).trans (adj.homEquiv_unit A _ _))
    rw [injectiveHomologyIsoExt_onSucc (I₀) A n z',
      injectiveHomologyIsoExt_onSucc I (F.obj A) n z]
    change (I₀).extMk z'.val (n + 2) rfl z'.property =
      (Ext.mk₀ u).comp ((I.extMk z.val (n + 2) rfl z.property).mapExactFunctor G) (zero_add _)
    rw [ext_mapExactFunctor_injectiveMk G I rfl z.val z.property]
    let Z := LinearMap.ker ((K₀).d (n + 1) (n + 2)).hom
    let w : Z := ⟨u ≫ G.map z.val, by rw [← hz']; exact z'.property⟩
    let e (q : Z) : Ext A (G.obj Y) (n + 1) := (I₀).extMk q.val (n + 2) rfl q.property
    have hz : z.val ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := z.property
    have he : (Ext.mk₀ u).comp ((I₀).extMk (G.map z.val) (n + 2) rfl
        (by change G.map z.val ≫ G.map (I.cocomplex.d (n + 1) (n + 2)) = 0
            rw [← G.map_comp, hz, G.map_zero])) (zero_add _) = e w :=
      (I₀).mk₀_comp_extMk _ _ rfl _ u
    exact (congrArg e (Subtype.ext hz')).trans he.symm

end Injective

section Projective

variable [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
  [G.PreservesProjectiveObjects] {A : D} (P : ProjectiveResolution A)

local notation "J" => F.mapProjectiveResolution P
local notation "J₀" => G.mapProjectiveResolution (J)
local notation "K" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (J)) R Y
local notation "K₀" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex P) R (Functor.obj G Y)

set_option backward.isDefEq.respectTransparency false in
private def adjunctionUnitResolutionHom :
    ProjectiveResolution.Hom P (J₀) (adj.unit.app A) where
  hom :=
    { f := fun i ↦ adj.unit.app (P.complex.X i)
      comm' := by
        intro i j _
        exact (adj.unit.naturality (P.complex.d i j)).symm }
  hom_f_zero_comp_π_f_zero := by
    change adj.unit.app (P.complex.X 0) ≫ (J₀).π.f 0 =
      P.π.f 0 ≫ ((ChainComplex.single₀ D).map (adj.unit.app A)).f 0
    have hπ := (LeftDerived.mapProjectiveResolution_augmentation_zero G (J)).trans
      (congrArg G.map (LeftDerived.mapProjectiveResolution_augmentation_zero F P))
    rw [hπ, ChainComplex.single₀_map_f_zero]
    exact (adj.unit.naturality (P.π.f 0)).symm

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transposition on a projective resolution computes the Ext transposition
defined by the exact right adjoint and the unit. -/
theorem projectiveHomologyIsoExt_adjunction (φ : (K) ⟶ (K₀))
    (hφ : ∀ (i : ℕ) (f : (J).complex.X i ⟶ Y),
      φ.f i f = adj.homEquiv (P.complex.X i) Y f)
    (n : ℕ) :
    HomologicalComplex.homologyMap φ n ≫ (projectiveHomologyIsoExt P (G.obj Y) n).hom =
      (projectiveHomologyIsoExt (J) Y n).hom ≫ extAdjunctionMap (R := R) adj A Y n := by
  let _ := HasDerivedCategory.standard C
  let _ := HasDerivedCategory.standard D
  let u := adj.unit.app A
  cases n with
  | zero =>
    refine homologyMap_eq_of_cycleClass 0 0 1 CochainComplex.prev_nat_zero
      (CochainComplex.next ℕ 0) φ _ _ _ ?_
    intro z
    let z' := cycleRepresentativeMap 0 0 1 φ z
    have hz' : z'.val = adj.unit.app (P.complex.X 0) ≫ G.map z.val :=
      (cycleRepresentativeMap_val 0 0 1 φ z).trans
        ((hφ 0 z.val).trans (adj.homEquiv_unit _ Y _))
    obtain ⟨w, hw⟩ := CokernelCofork.IsColimit.desc' (J).isColimitCokernelCofork z.val
      (projectiveCochain_isCycle (J) Y 0 z)
    change (J).π.f 0 ≫ w = z.val at hw
    have hπ := LeftDerived.mapProjectiveResolution_augmentation_zero F P
    have hn : adj.unit.app (P.complex.X 0) ≫ G.map (F.map (P.π.f 0)) = P.π.f 0 ≫ u :=
      (adj.unit.naturality (P.π.f 0)).symm
    have hw' : z'.val = P.π.f 0 ≫ (u ≫ G.map w) := by
      rw [hz', ← hw, G.map_comp, hπ, ← Category.assoc, hn, Category.assoc]
    rw [projectiveHomologyIsoExt_onZero P (G.obj Y) (u ≫ G.map w) z' hw',
      projectiveHomologyIsoExt_onZero (J) Y w z hw.symm]
    change Ext.mk₀ (u ≫ G.map w) =
      (Ext.mk₀ u).comp ((Ext.mk₀ w).mapExactFunctor G) (zero_add 0)
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  | succ n =>
    refine homologyMap_eq_of_cycleClass n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
      (CochainComplex.next ℕ (n + 1)) φ _ _ _ ?_
    intro z
    let z' := cycleRepresentativeMap n (n + 1) (n + 2) φ z
    let ψ := adjunctionUnitResolutionHom adj P
    have hz' : z'.val = ψ.hom.f (n + 1) ≫ G.map z.val :=
      (cycleRepresentativeMap_val n (n + 1) (n + 2) φ z).trans
        ((hφ (n + 1) z.val).trans (adj.homEquiv_unit _ Y _))
    rw [projectiveHomologyIsoExt_onSucc P (G.obj Y) n z',
      projectiveHomologyIsoExt_onSucc (J) Y n z]
    let Z := LinearMap.ker ((K₀).d (n + 1) (n + 2)).hom
    let w : Z := ⟨ψ.hom.f (n + 1) ≫ G.map z.val, by rw [← hz']; exact z'.property⟩
    let e (q : Z) : Ext A (G.obj Y) (n + 1) :=
      P.extMk q.val (n + 2) rfl (projectiveCochain_isCycle P (G.obj Y) (n + 1) q)
    have hz := projectiveCochain_isCycle (J) Y (n + 1) z
    change e z' = (Ext.mk₀ u).comp ((J).extMk z.val (n + 2) rfl hz |>.mapExactFunctor G) (zero_add _)
    rw [ext_mapExactFunctor_projectiveMk G (J) rfl z.val hz]
    have he : (Ext.mk₀ u).comp ((J₀).extMk (G.map z.val) (n + 2) rfl
        (by change G.map ((J).complex.d (n + 2) (n + 1)) ≫ G.map z.val = 0
            rw [← G.map_comp, hz, G.map_zero])) (zero_add _) = e w :=
      (J₀).mk₀_comp_extMk _ _ rfl _ ψ
    exact (congrArg e (Subtype.ext hz')).trans he.symm

end Projective

end Adjunction

end ClassicalFPP

namespace ClassicalFPP

universe u₀ v₀ t₀

variable {R : Type t₀} [Ring R] {C : Type u₀} [Category.{v₀} C] [Abelian C] [Linear R C]
  [HasExt.{v₀} C] {X Y : C}

set_option backward.isDefEq.respectTransparency false in
private theorem exists_standard_cycle_representative
    (K : CochainComplex (ModuleCat.{v₀} R) ℕ) (i j k : ℕ)
    (hi : (ComplexShape.up ℕ).prev j = i) (hk : (ComplexShape.up ℕ).next j = k)
    (z : K.cycles j) :
    ∃ z₀ : LinearMap.ker (K.d j k).hom,
      cycleClass K i j k hi hk z₀ = K.homologyπ j z ∧ z₀.val = K.iCycles j z := by
  let S := K.sc' i j k
  let c := K.cyclesIsoSc' i j k hi hk
  let e := K.homologyIsoSc' i j k hi hk
  let z₀ := S.moduleCatCyclesIso.hom (c.hom z)
  refine ⟨z₀, ?_, ?_⟩
  · have h : c.hom ≫ S.moduleCatCyclesIso.hom ≫ cycleClass K i j k hi hk = K.homologyπ j := by
      dsimp only [cycleClass]
      change c.hom ≫ S.moduleCatCyclesIso.hom ≫ S.moduleCatCyclesIso.inv ≫
        S.homologyπ ≫ e.inv = K.homologyπ j
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      have hπ : c.hom ≫ S.homologyπ = K.homologyπ j ≫ e.hom :=
        (HomologicalComplex.π_homologyIsoSc'_hom K i j k hi hk).symm
      rw [← Category.assoc, hπ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact congrArg (fun f ↦ f z) h
  · have h : c.hom ≫ S.moduleCatCyclesIso.hom ≫ S.moduleCatLeftHomologyData.i = K.iCycles j := by
      rw [ShortComplex.moduleCatCyclesIso_hom_i, HomologicalComplex.cyclesIsoSc'_hom_iCycles]
    exact congrArg (fun f ↦ f z) h

/-- Positive-degree injective Hom--Ext comparison on an ordinary cocycle
representative, expressed using Mathlib's native Ext constructor. -/
theorem injectiveHomologyIsoExt_apply_cycle_succ (I : InjectiveResolution Y) (X : C) (n : ℕ)
    (z : (injectiveExtCochains (R := R) I X).cycles (n + 1))
    (f : X ⟶ I.cocomplex.X (n + 1))
    (hz : (injectiveExtCochains (R := R) I X).iCycles (n + 1) z = f)
    (hf : f ≫ I.cocomplex.d (n + 1) (n + 2) = 0) :
    (injectiveHomologyIsoExt I X (n + 1)).hom
      ((injectiveExtCochains (R := R) I X).homologyπ (n + 1) z) = I.extMk f (n + 2) rfl hf := by
  obtain ⟨z₀, hc, hv⟩ := exists_standard_cycle_representative (injectiveExtCochains (R := R) I X)
    n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1)) z
  have h := injectiveHomologyIsoExt_onSucc I X n z₀
  rw [hc] at h
  simpa only [hv.trans hz] using h

/-- Positive-degree projective Hom--Ext comparison on an ordinary cocycle
representative, expressed using Mathlib's native Ext constructor. -/
theorem projectiveHomologyIsoExt_apply_cycle_succ (P : ProjectiveResolution X) (Y : C) (n : ℕ)
    (z : (P.complex.linearYonedaObj R Y).cycles (n + 1))
    (f : P.complex.X (n + 1) ⟶ Y)
    (hz : (P.complex.linearYonedaObj R Y).iCycles (n + 1) z = f)
    (hf : P.complex.d (n + 2) (n + 1) ≫ f = 0) :
    (projectiveHomologyIsoExt P Y (n + 1)).hom
      ((P.complex.linearYonedaObj R Y).homologyπ (n + 1) z) = P.extMk f (n + 2) rfl hf := by
  obtain ⟨z₀, hc, hv⟩ := exists_standard_cycle_representative (P.complex.linearYonedaObj R Y)
    n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1)) z
  have h := projectiveHomologyIsoExt_onSucc P Y n z₀
  rw [hc] at h
  simpa only [hv.trans hz] using h

/-- Degree-zero injective Hom--Ext comparison is the original morphism. -/
theorem injectiveHomologyIsoExt_apply_cycle_zero (I : InjectiveResolution Y) (X : C)
    (z : (injectiveExtCochains (R := R) I X).cycles 0) (f : X ⟶ Y)
    (hz : (injectiveExtCochains (R := R) I X).iCycles 0 z = f ≫ I.ι.f 0) :
    (injectiveHomologyIsoExt I X 0).hom ((injectiveExtCochains (R := R) I X).homologyπ 0 z) =
      Abelian.Ext.mk₀ f := by
  obtain ⟨z₀, hc, hv⟩ := exists_standard_cycle_representative (injectiveExtCochains (R := R) I X)
    0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) z
  have h := injectiveHomologyIsoExt_onZero I X f z₀ (hv.trans hz)
  rw [hc] at h
  exact h

/-- Degree-zero projective Hom--Ext comparison is the original morphism. -/
theorem projectiveHomologyIsoExt_apply_cycle_zero (P : ProjectiveResolution X) (Y : C)
    (z : (P.complex.linearYonedaObj R Y).cycles 0) (f : X ⟶ Y)
    (hz : (P.complex.linearYonedaObj R Y).iCycles 0 z = P.π.f 0 ≫ f) :
    (projectiveHomologyIsoExt P Y 0).hom ((P.complex.linearYonedaObj R Y).homologyπ 0 z) =
      Abelian.Ext.mk₀ f := by
  obtain ⟨z₀, hc, hv⟩ := exists_standard_cycle_representative (P.complex.linearYonedaObj R Y)
    0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) z
  have h := projectiveHomologyIsoExt_onZero P Y f z₀ (hv.trans hz)
  rw [hc] at h
  exact h

end ClassicalFPP
