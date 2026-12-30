import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.PairKernels
import ClassicalFPP.PairProducts
import ClassicalFPP.RationalSemisimple
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits ClassicalFPP.RationalComodule
open scoped MonoidAlgebra

namespace ClassicalFPP.Representations

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

/-- A morphism factors through a surjection if it vanishes on its kernel. -/
theorem exists_factor_of_kernel_le {S X Y : Representations.{u} P}
    (q : S ⟶ X) (hq : Function.Surjective (linearMap q)) (f : S ⟶ Y)
    (hker : (linearMap q).ker ≤ (linearMap f).ker) :
    ∃ a : X ⟶ Y, q ≫ a = f := by
  have he : kernelInclusion q ≫ f = 0 := by
    apply hom_ext
    rw [linearMap_comp, linearMap_zero, ← LinearMap.range_le_ker_iff, range_kernelInclusion]
    exact hker
  obtain ⟨a, ha⟩ := CokernelCofork.IsColimit.desc' (isColimitCokernelOfKer
    (kernelInclusion q) q (kernelInclusion_comp q) hq (range_kernelInclusion q).symm) f he
  exact ⟨a, ha⟩

theorem exists_factor_of_range_le {S X Y : Representations.{u} P}
    (i : X ⟶ Y) (hi : Function.Injective (linearMap i)) (f : S ⟶ Y)
    (hrange : (linearMap f).range ≤ (linearMap i).range) :
    ∃ a : S ⟶ X, a ≫ i = f := by
  have he : f ≫ cokernelProjection i = 0 := by
    apply hom_ext
    rw [linearMap_comp, linearMap_zero, ← LinearMap.range_le_ker_iff, ker_cokernelProjection]
    exact hrange
  obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' (isLimitKernelOfRange
    (cokernelProjection i) i (comp_cokernelProjection i) hi (ker_cokernelProjection i).symm) f he
  exact ⟨a, ha⟩

private theorem range_le_of_common_nonzero {X Y W : Representations.{u} P}
    (hX : X.IsIrreducible) (i : Y ⟶ W) (j : X ⟶ W)
    (v : X.V) (w : Y.V) (hv : v ≠ 0) (hvw : linearMap j v = linearMap i w) :
    (linearMap j).range ≤ (linearMap i).range := by
  let q := cokernelProjection i
  have hcomp : j ≫ q = 0 := by
    by_contra hn
    have he : linearMap (j ≫ q) v = 0 := by
      change linearMap q (linearMap j v) = 0
      rw [hvw]
      exact LinearMap.congr_fun (congrArg linearMap (comp_cokernelProjection i)) w
    exact hv ((hX.injective (j ≫ q) hn)
      (he.trans ((linearMap (j ≫ q)).map_zero).symm))
  rw [← ker_cokernelProjection i, LinearMap.range_le_ker_iff]
  exact congrArg linearMap hcomp

section CoefficientKernel

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  (hA : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
  (I : Representations.{u} P) (p : Module.Dual ℂ I.V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

/-- The largest submodule on which the given coefficient vanishes. -/
def coefficientKernel : I.StableSubmodule := by
  letI := I.coaction
  let K : Submodule ℂ I.V := ⨅ a : U, (p.comp (ρ I.action a)).ker
  have hstable (x : g) (v : I.V) (hv : v ∈ K) : I.action x v ∈ K := by
    rw [Submodule.mem_iInf] at hv ⊢
    intro a
    have he := hv (a * UniversalEnvelopingAlgebra.ι ℂ x)
    change p ((ρ I.action) (a * UniversalEnvelopingAlgebra.ι ℂ x) v) = 0 at he
    rw [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at he
    exact he
  exact ⟨lieStableSubcomoduleOfConnected hA hconn K
    (fun D v hv ↦ by
      have he := LinearMap.congr_fun (I.differential D) v
      exact he ▸ hstable (P.inclusion D) v hv),
    hstable⟩

theorem mem_coefficientKernel (v : I.V) :
    letI := I.coaction
    v ∈ (coefficientKernel hA hconn I p).carrier ↔
      ∀ a : U, p ((ρ I.action) a v) = 0 := by
  letI := I.coaction
  change v ∈ (⨅ a : U, (p.comp (ρ I.action a)).ker) ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]

local notation "K" => coefficientKernel hA hconn I p
local notation "C" => (K).quotientGK
local notation "π" => ofMap (K).projection (K).projection_intertwines

/-- If a quotient kernel is annihilated by the coefficient, the quotient
map factors the projection to the ambient coefficient quotient. -/
theorem exists_map_to_coefficientQuotient
    {S X : Representations.{u} P} (i : S ⟶ I) (q : S ⟶ X)
    (hq : Function.Surjective (linearMap q))
    (hvanish : ∀ v : S.V, linearMap q v = 0 → p (linearMap i v) = 0) :
    ∃ f : X ⟶ (C), q ≫ f = i ≫ (π) := by
  apply exists_factor_of_kernel_le q hq (i ≫ (π))
  intro v hv
  letI := I.coaction
  letI := S.envelopingModule
  letI := I.envelopingModule
  letI := X.envelopingModule
  let a := envelopingLinearMap (morphism_intertwines i)
  let b := envelopingLinearMap (morphism_intertwines q)
  change (K).carrier.carrier.mkQ (linearMap i v) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (mem_coefficientKernel hA hconn I p _).mpr
  intro r
  have hz : linearMap q (r • v) = 0 := by
    change b (r • v) = 0
    rw [map_smul, show b v = 0 from hv, smul_zero]
  change p (r • a v) = 0
  rw [← map_smul a]
  exact hvanish (r • v) hz

include hA hconn in
/-- Pointed realizations of the selected irreducible constituent factor
through a single realized source. The maps into the common source
commute with the inclusion into the ambient induced module. -/
theorem exists_common_selected_source
    {S X : Representations.{u} P} (hX : X.IsIrreducible) (i : S ⟶ I) (q : S ⟶ X)
    (hq : Function.Surjective (linearMap q))
    (hvanish : ∀ v : S.V, linearMap q v = 0 → p (linearMap i v) = 0)
    (e : I.V) (he : p e ≠ 0) (v : S.V) (hv : linearMap i v = e) :
    ∃ (T : Representations.{u} P) (j : T ⟶ I) (r : T ⟶ X),
      Function.Injective (linearMap j) ∧ Function.Surjective (linearMap r) ∧
      ∀ (S' X' : Representations.{u} P) (hX' : X'.IsIrreducible) (i' : S' ⟶ I) (q' : S' ⟶ X'),
        Function.Surjective (linearMap q') →
        (∀ v' : S'.V, linearMap q' v' = 0 → p (linearMap i' v') = 0) →
        (∃ v' : S'.V, linearMap i' v' = e) →
        ∃ (u : S' ⟶ T) (a : X' ≅ X), u ≫ j = i' ∧ u ≫ r = q' ≫ a.hom := by
  letI := I.coaction
  obtain ⟨f, hf⟩ := exists_map_to_coefficientQuotient hA hconn I p i q hq hvanish
  have hπe : linearMap (π) e ≠ 0 := by
    intro hz
    apply he
    have hh := (mem_coefficientKernel hA hconn I p e).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hz) (1 : U)
    simpa only [map_one, Module.End.one_apply] using hh
  have hfe : linearMap f (linearMap q v) = linearMap (π) e := by
    exact (LinearMap.congr_fun (congrArg linearMap hf) v).trans (congrArg (linearMap (π)) hv)
  have hf₀ : f ≠ 0 := by
    intro hz
    apply hπe
    rw [hz, linearMap_zero, LinearMap.zero_apply] at hfe
    exact hfe.symm
  have hfi := hX.injective f hf₀
  letI : Mono f := mono_of_injective f hfi
  letI : Epi (π) := epi_of_surjective _ (K).carrier.carrier.mkQ_surjective
  let T := pullback (π) f
  let j : T ⟶ I := pullback.fst (π) f
  let r : T ⟶ X := pullback.snd (π) f
  refine ⟨T, j, r, injective_of_mono j, surjective_of_epi r, ?_⟩
  intro S' X' hX' i' q' hq' hvanish'
  rintro ⟨v', hv'⟩
  obtain ⟨f', hf'⟩ := exists_map_to_coefficientQuotient hA hconn I p i' q' hq' hvanish'
  have hf'e : linearMap f' (linearMap q' v') = linearMap (π) e := by
    exact (LinearMap.congr_fun (congrArg linearMap hf') v').trans (congrArg (linearMap (π)) hv')
  have hqv' : linearMap q' v' ≠ 0 := by
    intro hz
    apply hπe
    rw [hz, map_zero] at hf'e
    exact hf'e.symm
  have hle := range_le_of_common_nonzero hX' f f' (linearMap q' v') (linearMap q v)
    hqv' (hf'e.trans hfe.symm)
  obtain ⟨a, ha⟩ := exists_factor_of_range_le f hfi f' hle
  have ha₀ : a ≠ 0 := by
    intro hz
    apply hπe
    have hh := LinearMap.congr_fun (congrArg linearMap ha) (linearMap q' v')
    rw [hz, linearMap_comp, LinearMap.comp_apply, linearMap_zero, LinearMap.zero_apply,
      map_zero, hf'e] at hh
    exact hh.symm
  let E := SectionThree.irreduciblePairComparisonIso hX' hX a ha₀
  have hcomm : i' ≫ (π) = (q' ≫ E.hom) ≫ f := by
    rw [← hf', Category.assoc]
    change q' ≫ f' = q' ≫ a ≫ f
    rw [ha]
  let u := pullback.lift i' (q' ≫ E.hom) hcomm
  exact ⟨u, E, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

end CoefficientKernel

section CompactMultiplicity

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
  (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
  {I : Representations.{u} P}
  {D : Type u} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
  (d : TauCeti.Comodule ℂ A D)

include hA hred in
private theorem exists_compact_retraction
    (j : letI := d; letI := I.coaction; TauCeti.Comodule.Hom ℂ A D I.V)
    (hj : Function.Injective j) :
    letI := d
    letI := I.coaction
    ∃ r : TauCeti.Comodule.Hom ℂ A I.V D, ∀ t, r (j t) = t := by
  letI := d
  letI := I.coaction
  let K := WithConv (A →ₐ[ℂ] ℂ)
  let ρ := pointRepresentation d
  let σ := pointRepresentation I.coaction
  let F := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ
    (pointHomEquiv hA d I.coaction j)
  letI : IsSemisimpleModule ℂ[K] σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
      (pointRepresentation_semisimple hA hred I.coaction)
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property F
    (show Function.Injective F from hj) (LinearMap.id (R := ℂ[K]) (M := ρ.asModule))
  exact ⟨(pointHomEquiv hA I.coaction d).symm
    ((Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm r),
    fun t ↦ LinearMap.congr_fun hr t⟩

include hA hred hconn in
/-- If every realized quotient retains the entire multiplicity space of
a fixed simple compact type, all such realizations factor through a
single realized source. -/
theorem exists_common_selected_source_of_full_compact_multiplicity
    (hs : letI := d; ∀ U : TauCeti.Subcomodule ℂ A D, U = ⊥ ∨ U = ⊤)
    {S X : Representations.{u} P} (hX : X.IsIrreducible) (i : S ⟶ I) (q : S ⟶ X)
    (hi : Function.Injective (linearMap i)) (hq : Function.Surjective (linearMap q))
    (hocc : letI := d; letI := I.coaction
      ∃ b : TauCeti.Comodule.Hom ℂ A D I.V, b.toLinearMap ≠ 0)
    (hfull : ∀ (S' : Representations.{u} P) (i' : S' ⟶ I) (q' : S' ⟶ X),
      Function.Injective (linearMap i') → Function.Surjective (linearMap q') →
      letI := d
      letI := S'.coaction
      letI := I.coaction
      letI := X.coaction
      Function.Surjective (postcompose (U := D) (toComoduleHom (morphism_intertwines i'))) ∧
      Function.Injective (postcompose (U := D) (toComoduleHom (morphism_intertwines q')))) :
    ∃ (T : Representations.{u} P) (j : T ⟶ I) (r : T ⟶ X),
      Function.Injective (linearMap j) ∧ Function.Surjective (linearMap r) ∧
      ∀ (S' : Representations.{u} P) (i' : S' ⟶ I) (q' : S' ⟶ X),
        Function.Injective (linearMap i') → Function.Surjective (linearMap q') →
        ∃ (u : S' ⟶ T) (a : X ≅ X), u ≫ j = i' ∧ u ≫ r = q' ≫ a.hom := by
  letI := d
  letI := I.coaction
  obtain ⟨b, hb⟩ := hocc
  obtain ⟨p, hp⟩ := exists_compact_retraction hA hred d b
    (simple_hom_injective d I.coaction hs b hb)
  obtain ⟨t, ht⟩ : ∃ t : D, b t ≠ 0 := by
    by_contra! h
    exact hb (LinearMap.ext h)
  let e := b t
  have ht₀ : t ≠ 0 := fun h ↦ ht (h.symm ▸ b.toLinearMap.map_zero)
  let l : ℂ →ₗ[ℂ] D := LinearMap.id.smulRight t
  have hl : Function.Injective l := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro a ha
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.mp (show a • t = 0 from ha)).resolve_right ht₀
  obtain ⟨ω, hω⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  have htω : ω t = 1 := by simpa [l] using LinearMap.congr_fun hω (1 : ℂ)
  let ℓ : Module.Dual ℂ I.V := ω.comp p.toLinearMap
  have he : ℓ e ≠ 0 := by
    change ω (p (b t)) ≠ 0
    rw [hp, htω]
    exact one_ne_zero
  have lift_and_vanish (S' : Representations.{u} P) (i' : S' ⟶ I) (q' : S' ⟶ X)
      (hi' : Function.Injective (linearMap i')) (hq' : Function.Surjective (linearMap q')) :
      (∃ v : S'.V, linearMap i' v = e) ∧
      ∀ v : S'.V, linearMap q' v = 0 → ℓ (linearMap i' v) = 0 := by
    letI := S'.coaction
    letI := X.coaction
    obtain ⟨hincl, hquot⟩ := hfull S' i' q' hi' hq'
    let c := toComoduleHom (morphism_intertwines i')
    let qC := toComoduleHom (morphism_intertwines q')
    obtain ⟨a, ha⟩ := hincl b
    refine ⟨⟨a t, DFunLike.congr_fun ha t⟩, ?_⟩
    let N := (linearKernel q').asGK
    letI := N.coaction
    let n := kernelInclusion q'
    let nC := toComoduleHom (morphism_intertwines n)
    let F := p.comp (c.comp nC)
    have hF : F.toLinearMap = 0 := by
      by_contra hF₀
      have hsF : Function.Surjective F := by
        rcases hs F.range with hbF | htF
        · apply (hF₀ (LinearMap.ext (fun x ↦ ?_))).elim
          exact TauCeti.Subcomodule.mem_bot.mp
            (hbF ▸ TauCeti.Comodule.Hom.mem_range.mpr ⟨x, rfl⟩)
        · intro x
          exact TauCeti.Comodule.Hom.mem_range.mp (htF.symm ▸ TauCeti.Subcomodule.mem_top x)
      obtain ⟨g, hg⟩ := postcompose_surjective hred F hsF (TauCeti.Comodule.Hom.id ℂ A D)
      have hnq : postcompose qC (nC.comp g) = 0 := by
        ext x
        exact DFunLike.congr_fun (congrArg linearMap (kernelInclusion_comp q')) (g x)
      have hn : nC.comp g = 0 := hquot (hnq.trans (map_zero (postcompose qC)).symm)
      have htF : p (c ((nC.comp g) t)) = t := DFunLike.congr_fun hg t
      rw [hn, TauCeti.Comodule.Hom.zero_apply] at htF
      exact ht₀ (htF.symm.trans ((congrArg p c.toLinearMap.map_zero).trans p.toLinearMap.map_zero))
    intro v hv
    have hv' : v ∈ (linearMap q').ker := hv
    rw [← range_kernelInclusion q'] at hv'
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hv'
    rw [← hw]
    change ω (F w) = 0
    rw [show F w = 0 from LinearMap.congr_fun hF w, map_zero]
  obtain ⟨⟨v, hv⟩, hvanish⟩ := lift_and_vanish S i q hi hq
  obtain ⟨T, j, r, hj, hr, hall⟩ := exists_common_selected_source
    hA hconn I ℓ hX i q hq hvanish e he v hv
  refine ⟨T, j, r, hj, hr, ?_⟩
  intro S' i' q' hi' hq'
  obtain ⟨hlift, hv'⟩ := lift_and_vanish S' i' q' hi' hq'
  exact hall S' X hX i' q' hq' hv' hlift

include hA hred hconn in
/-- When a simple compact type has multiplicity one in the ambient module,
every realized irreducible subquotient retaining that type factors through
one realized source, with its quotient map respected up to isomorphism. -/
theorem exists_common_selected_source_of_compact_multiplicity_one
    (hs : letI := d; ∀ U : TauCeti.Subcomodule ℂ A D, U = ⊥ ∨ U = ⊤)
    (hm : letI := d; letI := I.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A D I.V) = 1)
    {S X : Representations.{u} P} (hX : X.IsIrreducible) (i : S ⟶ I) (q : S ⟶ X)
    (hi : Function.Injective (linearMap i)) (hq : Function.Surjective (linearMap q))
    (hocc : letI := d; letI := X.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A D X.V, f.toLinearMap ≠ 0) :
    ∃ (T : Representations.{u} P) (j : T ⟶ I) (r : T ⟶ X),
      Function.Injective (linearMap j) ∧ Function.Surjective (linearMap r) ∧
      ∀ (S' X' : Representations.{u} P) (_ : X'.IsIrreducible) (i' : S' ⟶ I) (q' : S' ⟶ X'),
        Function.Injective (linearMap i') → Function.Surjective (linearMap q') →
        (letI := d; letI := X'.coaction
          ∃ f : TauCeti.Comodule.Hom ℂ A D X'.V, f.toLinearMap ≠ 0) →
        ∃ (u : S' ⟶ T) (a : X' ≅ X), u ≫ j = i' ∧ u ≫ r = q' ≫ a.hom := by
  let := d
  let := I.coaction
  let _ : AddCommGroup (TauCeti.Comodule.Hom ℂ A D I.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨b, hb, _⟩ := finrank_eq_one_iff'.mp hm
  have hb₀ : b.toLinearMap ≠ 0 := fun he ↦
    hb (TauCeti.Comodule.Hom.ext fun t ↦ LinearMap.congr_fun he t)
  obtain ⟨T, j, r, hj, hr, hall⟩ :=
    exists_common_selected_source_of_full_compact_multiplicity
      hA hred hconn d hs hX i q hi hq ⟨b, hb₀⟩
      (fun _ i' q' hi' hq' ↦ (compactHom_of_multiplicity_one hred i' q' hi' hq' d hocc hm).2)
  refine ⟨T, j, r, hj, hr, ?_⟩
  intro S' X' hX' i' q' hi' hq' hocc'
  obtain ⟨e⟩ := nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    (V := I) hA hred hX' hX ⟨S', i', q', hi', hq'⟩ ⟨S, i, q, hi, hq⟩ d hs hocc' hocc hm
  have := epi_of_surjective q' hq'
  obtain ⟨u, a, hu, ha⟩ := hall S' i' (q' ≫ e.hom) hi' (surjective_of_epi _)
  exact ⟨u, e.trans a, hu, ha.trans (Category.assoc _ _ _)⟩

end CompactMultiplicity

end ClassicalFPP.Representations
