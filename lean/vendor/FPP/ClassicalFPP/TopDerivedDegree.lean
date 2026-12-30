import SharedGK.Modules.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

namespace ClassicalFPP.RightDerived

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]

local notation "t" => DerivedCategory.Plus.TStructure.t
local notation "H" => DerivedCategory.Plus.homologyFunctor
local notation "S" => DerivedCategory.Plus.singleFunctor
local notation "j" => DerivedCategory.Plus.ι

private def singleHomologyIso (n : ℤ) :
    S C n ⋙ H C n ≅ 𝟭 C :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Plus.singleFunctorιIso C n) _ ≪≫
    DerivedCategory.singleFunctorCompHomologyFunctorIso C n

private theorem exists_iso_single_of_oneDegree (X : Plus C) (n : ℤ)
    [X.IsGE n] [X.IsLE n] : ∃ Y : C, Nonempty (X ≅ (S C n).obj Y) := by
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE ((j).obj X) n
  exact ⟨Y, ⟨(Functor.FullyFaithful.ofFullyFaithful j).preimageIso
    (e ≪≫ ((Plus.singleFunctorιIso C n).app Y).symm)⟩⟩

/-- The object concentrated in one degree is identified with its own cohomology
placed in that degree. The isomorphism induces the identity on cohomology. -/
private def oneDegreeIso (X : Plus C) (n : ℤ) [X.IsGE n] [X.IsLE n] :
    X ≅ (S C n).obj ((H C n).obj X) :=
  let e := (exists_iso_single_of_oneDegree X n).choose_spec.some
  e ≪≫ (S C n).mapIso (((H C n).mapIso e ≪≫
    (singleHomologyIso (C := C) n).app _).symm)

private theorem oneDegreeIso_homology (X : Plus C) (n : ℤ) [X.IsGE n] [X.IsLE n] :
    (H C n).map (oneDegreeIso X n).hom ≫
      (singleHomologyIso n).hom.app ((H C n).obj X) = 𝟙 _ := by
  let e := (exists_iso_single_of_oneDegree X n).choose_spec.some
  let ψ := (H C n).mapIso e ≪≫ (singleHomologyIso n).app (exists_iso_single_of_oneDegree X n).choose
  change (H C n).map (e.hom ≫ (S C n).map ψ.inv) ≫
    (singleHomologyIso n).hom.app ((H C n).obj X) = _
  have hnat := (singleHomologyIso n).hom.naturality ψ.inv
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at hnat
  rw [Functor.map_comp, Category.assoc, hnat]
  rw [← Category.assoc]
  exact ψ.hom_inv_id

private theorem oneDegree_hom_ext (X : Plus C) (n : ℤ) [X.IsGE n] [X.IsLE n]
    {Y : C} {f g : X ⟶ (S C n).obj Y} (h : (H C n).map f = (H C n).map g) : f = g := by
  let e := oneDegreeIso X n
  have Hfull : ∀ k : (S C n).obj ((H C n).obj X) ⟶ (S C n).obj Y,
      ∃ l : (H C n).obj X ⟶ Y, (S C n).map l = k := by
    intro k
    obtain ⟨l, hl⟩ := (DerivedCategory.singleFunctor C n).map_surjective
      (((Plus.singleFunctorιIso C n).app _).inv ≫ (j).map k ≫
        ((Plus.singleFunctorιIso C n).app _).hom)
    refine ⟨l, (Functor.map_injective j) ?_⟩
    have he := (Plus.singleFunctorιIso C n).hom.naturality l
    change (j).map ((S C n).map l) ≫ _ = _ at he
    rw [hl] at he
    change (j).map ((S C n).map l) ≫ ((Plus.singleFunctorιIso C n).app Y).hom =
      ((Plus.singleFunctorιIso C n).app ((H C n).obj X)).hom ≫
        ((Plus.singleFunctorιIso C n).app ((H C n).obj X)).inv ≫ (j).map k ≫
          ((Plus.singleFunctorιIso C n).app Y).hom at he
    have he' := congrArg (fun v ↦ v ≫ ((Plus.singleFunctorιIso C n).app Y).inv) he
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using he'
  obtain ⟨f₀, hf⟩ := Hfull (e.inv ≫ f)
  obtain ⟨g₀, hg⟩ := Hfull (e.inv ≫ g)
  have hfg : (H C n).map ((S C n).map f₀) = (H C n).map ((S C n).map g₀) := by
    rw [hf, hg, Functor.map_comp, Functor.map_comp, h]
  have h₀ : f₀ = g₀ := by
    apply (cancel_epi ((singleHomologyIso n).hom.app ((H C n).obj X))).mp
    have hf₀ := (singleHomologyIso n).hom.naturality f₀
    have hg₀ := (singleHomologyIso n).hom.naturality g₀
    simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at hf₀ hg₀
    exact hf₀.symm.trans ((congrArg (fun v ↦ v ≫ (singleHomologyIso n).hom.app Y) hfg).trans hg₀)
  apply (cancel_epi e.inv).mp
  rw [← hf, ← hg, h₀]

private theorem isIso_homology_mor₂ (T : Triangle (Plus C)) (hT : T ∈ distTriang _)
    (n : ℤ) (h₀ : IsZero ((H C n).obj T.obj₁))
    (h₁ : IsZero ((H C (n + 1)).obj T.obj₁)) : IsIso ((H C n).map T.mor₂) := by
  let U := (j).mapTriangle.obj T
  have hU := Functor.map_distinguished j T hT
  have hm := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff U hU n).mpr
    (h₀.eq_of_src _ _)
  have he := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff U hU n (n + 1) rfl).mpr
    (h₁.eq_of_tgt _ _)
  letI : Mono ((H C n).map T.mor₂) := hm
  letI : Epi ((H C n).map T.mor₂) := he
  exact isIso_of_mono_of_epi _

private theorem isIso_homology_truncLE (X : Plus C) (q a : ℤ) (ha : a ≤ q) :
    IsIso ((H C a).map (((t).truncLEι q).app X)) := by
  let T := ((t).triangleLEGT q).obj X
  let U := (j).mapTriangle.obj T
  have hU := Functor.map_distinguished j T ((t).triangleLEGT_distinguished q X)
  have hq (k : ℤ) (hk : k ≤ q) : IsZero ((H C k).obj T.obj₃) := by
    letI : T.obj₃.IsGE (q + 1) := by change (((t).truncGT q).obj X).IsGE (q + 1); infer_instance
    exact Plus.isZero_homology_of_isGE _ (q + 1) _ (by lia)
  haveI : Mono ((H C a).map (((t).truncLEι q).app X)) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff U hU (a - 1) a (by lia)).mpr
      ((hq (a - 1) (by lia)).eq_of_src _ _)
  haveI : Epi ((H C a).map (((t).truncLEι q).app X)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff U hU a).mpr
      ((hq a ha).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable (F : Plus C ⥤ Plus D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]

/-- A bound for the cohomology objects of a fixed complex suffices for
the upper bound after applying the outer functor. -/
theorem isZero_homology_above_of_cohomologyBounds (p : ℤ) (X : Plus C) (q n : ℤ)
    (hX : X.IsLE q) (hn : q + p < n)
    (hF : ∀ a ≤ q, a + p < n →
      IsZero ((H D n).obj (F.obj ((S C a).obj ((H C a).obj X))))) :
    IsZero ((H D n).obj (F.obj X)) := by
  have step (m : ℕ) (q : ℤ) (X : Plus C)
      (hge : X.IsGE (q - m)) (hle : X.IsLE q) (hn : q + p < n)
      (hF : ∀ a ≤ q, a + p < n →
        IsZero ((H D n).obj (F.obj ((S C a).obj ((H C a).obj X))))) :
      IsZero ((H D n).obj (F.obj X)) := by
    induction m generalizing q X with
    | zero =>
      letI : X.IsGE q := by simpa using hge
      letI : X.IsLE q := hle
      exact (hF q le_rfl hn).of_iso ((H D n).mapIso (F.mapIso (oneDegreeIso X q)))
    | succ m ih =>
      letI : X.IsGE (q - (m + 1 : ℕ)) := hge
      letI : X.IsLE q := hle
      let A := ((t).truncLE (q - 1)).obj X
      let B := ((t).truncGT (q - 1)).obj X
      have hA : IsZero ((H D n).obj (F.obj A)) := by
        have hAge : A.IsGE ((q - 1) - (m : ℤ)) := by
          have he : (q - 1) - (m : ℤ) = q - (m + 1 : ℕ) := by lia
          rw [he]
          change (t).IsGE (((t).truncLE (q - 1)).obj X) (q - (m + 1 : ℕ))
          letI : (t).IsGE X (q - (m + 1 : ℕ)) := hge
          infer_instance
        have hAle : A.IsLE (q - 1) := by dsimp [A]; infer_instance
        refine ih (q - 1) A hAge hAle (by lia) ?_
        intro a ha hna
        letI := isIso_homology_truncLE X (q - 1) a ha
        let e := asIso ((H C a).map (((t).truncLEι (q - 1)).app X))
        exact (hF a (by lia) hna).of_iso ((H D n).mapIso (F.mapIso ((S C a).mapIso e)))
      have hB : IsZero ((H D n).obj (F.obj B)) := by
        letI : B.IsLE q := by dsimp [B]; infer_instance
        letI : B.IsGE q := by dsimp [B]; infer_instance
        let T := ((t).triangleLEGT (q - 1)).obj X
        letI := isIso_homology_mor₂ T ((t).triangleLEGT_distinguished _ _)
          q (Plus.isZero_homology_of_isLE A (q - 1) q (by lia))
          (Plus.isZero_homology_of_isLE A (q - 1) (q + 1) (by lia))
        let e := asIso ((H C q).map T.mor₂)
        exact (hF q le_rfl hn).of_iso
          ((H D n).mapIso (F.mapIso (oneDegreeIso B q ≪≫ (S C q).mapIso e.symm)))
      let T := (j).mapTriangle.obj (F.mapTriangle.obj (((t).triangleLEGT (q - 1)).obj X))
      have hT : T ∈ distTriang _ :=
        Functor.map_distinguished j _ (Functor.map_distinguished F _ ((t).triangleLEGT_distinguished _ X))
      exact (DerivedCategory.HomologySequence.exact₂ T hT n).isZero_of_both_isZero hA hB
  obtain ⟨b, hb⟩ := X.property
  have hb' : X.IsGE b := (Plus.isGE_ι_obj_iff X b).mp hb
  by_cases h : b ≤ q
  · exact step (q - b).toNat q X (by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr h), sub_sub_cancel]
      exact hb') hX hn hF
  · have hz : IsZero X := (IsZero.iff_id_eq_zero X).mpr
      ((t).zero_of_isLE_of_isGE (𝟙 X) q b (lt_of_not_ge h) hX hb')
    exact (H D n).map_isZero (F.map_isZero hz)

/-- A uniform bound on single cohomology objects supplies the upper bound
for every bounded complex. -/
theorem isZero_homology_above
    (p : ℤ) (hF : ∀ X : C, ∀ a n : ℤ, a + p < n →
      IsZero ((H D n).obj (F.obj ((S C a).obj X))))
    (X : Plus C) (q n : ℤ) (hX : X.IsLE q) (hn : q + p < n) :
    IsZero ((H D n).obj (F.obj X)) :=
  isZero_homology_above_of_cohomologyBounds F p X q n hX hn
    (fun a _ ha ↦ hF ((H C a).obj X) a n ha)

/-- Canonical comparison of the top degree with the result of applying the
outer functor to the highest cohomology object, placed in its original degree. -/
def topDegreeIso_of_cohomologyBounds (p q : ℤ) (L : E ⥤ Plus C) (hL : ∀ X, (L.obj X).IsLE q)
    (hF : ∀ (X : E) (a n : ℤ), a < q → a + p < n →
      IsZero ((H D n).obj (F.obj ((S C a).obj ((H C a).obj (L.obj X)))))) :
    L ⋙ F ⋙ H D (q + p) ≅ (L ⋙ H C q) ⋙ S C q ⋙ F ⋙ H D (q + p) := by
  let φ : 𝟭 (Plus C) ⟶ (t).truncGT (q - 1) := (t).truncGTπ (q - 1)
  have eφ₀ (X : E) : IsIso ((H C q).map (φ.app (L.obj X))) := by
    let A := ((t).truncLE (q - 1)).obj (L.obj X)
    let T := ((t).triangleLEGT (q - 1)).obj (L.obj X)
    exact isIso_homology_mor₂ T ((t).triangleLEGT_distinguished _ _)
      q (Plus.isZero_homology_of_isLE A (q - 1) _ (by lia))
      (Plus.isZero_homology_of_isLE A (q - 1) _ (by lia))
  have eφ (X : E) : IsIso ((H D (q + p)).map (F.map (φ.app (L.obj X)))) := by
    let T := F.mapTriangle.obj (((t).triangleLEGT (q - 1)).obj (L.obj X))
    have hT := Functor.map_distinguished F _ ((t).triangleLEGT_distinguished (q - 1) (L.obj X))
    let A := ((t).truncLE (q - 1)).obj (L.obj X)
    have hz (n : ℤ) (hn : (q - 1) + p < n) : IsZero ((H D n).obj (F.obj A)) := by
      apply isZero_homology_above_of_cohomologyBounds F p A (q - 1) n inferInstance hn
      intro a ha hna
      letI := isIso_homology_truncLE (L.obj X) (q - 1) a ha
      let e := asIso ((H C a).map (((t).truncLEι (q - 1)).app (L.obj X)))
      exact (hF X a n (by lia) hna).of_iso ((H D n).mapIso (F.mapIso ((S C a).mapIso e)))
    exact isIso_homology_mor₂ T hT (q + p) (hz _ (by lia)) (hz _ (by lia))
  let U := L ⋙ (t).truncGT (q - 1)
  letI (X : E) : (U.obj X).IsGE q := by dsimp [U]; infer_instance
  letI (X : E) : (U.obj X).IsLE q := by
    letI : (L.obj X).IsLE q := hL X
    dsimp [U]
    infer_instance
  let sing : U ≅ (U ⋙ H C q) ⋙ S C q :=
    NatIso.ofComponents (fun X ↦ oneDegreeIso (U.obj X) q) (by
      intro X Y f
      apply oneDegree_hom_ext
      apply (cancel_mono ((singleHomologyIso (C := C) q).hom.app ((H C q).obj (U.obj Y)))).mp
      change (H C q).map (U.map f ≫ (oneDegreeIso (U.obj Y) q).hom) ≫ _ =
        (H C q).map ((oneDegreeIso (U.obj X) q).hom ≫ (S C q).map ((H C q).map (U.map f))) ≫ _
      simp only [Functor.map_comp, Category.assoc]
      have hnat := (singleHomologyIso (C := C) q).hom.naturality ((H C q).map (U.map f))
      simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at hnat
      rw [oneDegreeIso_homology, Category.comp_id, hnat]
      rw [← Category.assoc, oneDegreeIso_homology, Category.id_comp])
  let e₀ : L ⋙ H C q ≅ U ⋙ H C q :=
    NatIso.ofComponents (fun X ↦ asIso ((H C q).map (φ.app (L.obj X)))) (by
      intro X Y f
      simp only [asIso_hom, Functor.comp_map, ← Functor.map_comp]
      exact congrArg ((H C q).map) (φ.naturality (L.map f)))
  let e : L ⋙ F ⋙ H D (q + p) ≅ U ⋙ F ⋙ H D (q + p) :=
    NatIso.ofComponents (fun X ↦ asIso ((H D (q + p)).map (F.map (φ.app (L.obj X))))) (by
      intro X Y f
      simp only [asIso_hom, Functor.comp_map, ← Functor.map_comp]
      exact congrArg (fun f ↦ (H D (q + p)).map (F.map f)) (φ.naturality (L.map f)))
  exact e ≪≫ Functor.isoWhiskerRight sing (F ⋙ H D (q + p)) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerRight e₀.symm _

/-- A uniform upper bound supplies the cohomology-object bounds for the
top-degree comparison. -/
def topDegreeIso (p q : ℤ) (hF : ∀ X : C, ∀ a n : ℤ, a + p < n →
      IsZero ((H D n).obj (F.obj ((S C a).obj X))))
    (L : E ⥤ Plus C) (hL : ∀ X, (L.obj X).IsLE q) :
    L ⋙ F ⋙ H D (q + p) ≅ (L ⋙ H C q) ⋙ S C q ⋙ F ⋙ H D (q + p) :=
  topDegreeIso_of_cohomologyBounds F p q L hL (fun X a n _ h ↦ hF ((H C a).obj (L.obj X)) a n h)

end ClassicalFPP.RightDerived

