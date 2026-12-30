import ClassicalFPP.CompactGroupMultiplicity
import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.SeparatingPointRestriction

noncomputable section

set_option Elab.async false

open scoped Classical MonoidAlgebra TensorProduct
open Representation

namespace ClassicalFPP

universe u

open RationalComodule

/-- Rational intertwiners from a finite-dimensional comodule preserve
exactness over a linearly reductive coordinate algebra. -/
theorem compactMultiplicity_exact_at_middle {A U : Type*} {X Y Z : Type u} [CommRing A] [Bialgebra ℂ A]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [TauCeti.Comodule ℂ A U]
    [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ A X]
    [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ A Y]
    [AddCommGroup Z] [Module ℂ Z] [TauCeti.Comodule ℂ A Z]
    (hA : IsLinearlyReductive.{u} A) (i : TauCeti.Comodule.Hom ℂ A X Y)
    (q : TauCeti.Comodule.Hom ℂ A Y Z) (h : Function.Exact i q) :
    Function.Exact (postcompose (U := U) i) (postcompose (U := U) q) := by
  intro f
  constructor
  · intro hf
    let g := f.codRestrict i.range fun u ↦
      TauCeti.Comodule.Hom.mem_range.mpr ((h (f u)).mp (DFunLike.congr_fun hf u))
    let p := i.codRestrict i.range i.mem_range_self
    have hp : Function.Surjective p := by
      intro y
      obtain ⟨x, hx⟩ := TauCeti.Comodule.Hom.mem_range.mp y.property
      exact ⟨x, Subtype.ext hx⟩
    obtain ⟨a, ha⟩ := postcompose_surjective hA p hp g
    exact ⟨a, TauCeti.Comodule.Hom.ext fun u ↦ congrArg Subtype.val (DFunLike.congr_fun ha u)⟩
  · rintro ⟨g, rfl⟩
    exact TauCeti.Comodule.Hom.ext fun u ↦ (h _).mpr ⟨g u, rfl⟩

/-- Taking rational intertwiners from a finite-dimensional comodule preserves short exact
sequences over a linearly reductive coordinate algebra. -/
theorem compactMultiplicity_exact {A U : Type*} {X Y Z : Type u} [CommRing A] [Bialgebra ℂ A]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [TauCeti.Comodule ℂ A U]
    [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ A X]
    [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ A Y]
    [AddCommGroup Z] [Module ℂ Z] [TauCeti.Comodule ℂ A Z]
    (hA : IsLinearlyReductive.{u} A) (i : TauCeti.Comodule.Hom ℂ A X Y)
    (q : TauCeti.Comodule.Hom ℂ A Y Z) (hi : Function.Injective i)
    (h : Function.Exact i q) (hq : Function.Surjective q) :
    Function.Injective (postcompose (U := U) i) ∧
    Function.Exact (postcompose (U := U) i) (postcompose (U := U) q) ∧
    Function.Surjective (postcompose (U := U) q) :=
  ⟨postcompose_injective i hi, compactMultiplicity_exact_at_middle hA i q h,
    postcompose_surjective hA q hq⟩

namespace CompactType

set_option backward.isDefEq.respectTransparency false

attribute [local instance 2000] Semiring.toNonAssocSemiring

private theorem independent_isotypicComponents {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (T : ι → Type*) [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]
    [∀ i, IsSimpleModule R (T i)] (hdist : ∀ i j, (T i ≃ₗ[R] T j) → i = j) :
    iSupIndep (fun i ↦ isotypicComponent R M (T i)) := by
  classical
  let D (i : ι) := isotypicComponent R M (T i)
  have hsimple (i : {i : ι // D i ≠ ⊥}) :
      ∃ S : Submodule R M, Nonempty (S ≃ₗ[R] T i.val) := by
    by_contra h
    exact i.property (eq_bot_iff.mpr (sSup_le fun S he ↦ (h ⟨S, he⟩).elim))
  let F (i : {i : ι // D i ≠ ⊥}) : isotypicComponents R M := ⟨D i, by
    obtain ⟨S, ⟨e⟩⟩ := hsimple i
    exact ⟨S, IsSimpleModule.congr e, e.symm.isotypicComponent_eq⟩⟩
  apply iSupIndep_ne_bot.mp
  apply ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents R M)).comp (f := F)
  intro i j hij
  obtain ⟨S, ⟨e⟩⟩ := hsimple i
  let := IsSimpleModule.congr e
  have hS : S ≤ D j := by
    rw [← show D i = D j from congrArg Subtype.val hij]
    exact le_sSup ⟨e⟩
  obtain ⟨f⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent R M (T j.val)) S hS
  exact Subtype.ext (hdist _ _ (e.symm.trans f))

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => ℂ[WithConv (A →ₐ[ℂ] ℂ)]
private abbrev pointModule (τ : CompactType A₀) := (pointRepresentation τ.action).asModule

variable (A₀) in
/-- Isomorphism of compact types on all complex algebraic points. -/
def isomorphismSetoid : Setoid (CompactType A₀) where
  r τ σ := Nonempty (pointModule τ ≃ₗ[R] pointModule σ)
  iseqv := by
    constructor
    · intro τ; exact ⟨LinearEquiv.refl R (pointModule τ)⟩
    · rintro τ σ ⟨e⟩; exact ⟨e.symm⟩
    · rintro τ σ γ ⟨e⟩ ⟨f⟩; exact ⟨e.trans f⟩

/-- On a point-separated algebra, isomorphism on points is rational isomorphism. -/
theorem isomorphismSetoid_iff (hA : AlgebraicPointsSeparate A) (τ σ : CompactType A₀) :
    letI := τ.action
    letI := σ.action
    (isomorphismSetoid A₀).r τ σ ↔ ∃ f : TauCeti.Comodule.Hom ℂ A
      (Fin τ.dim → ℂ) (Fin σ.dim → ℂ), Function.Bijective f := by
  let := τ.action
  let := σ.action
  let E := (pointHomEquiv hA τ.action σ.action).trans
    (IntertwiningMap.equivLinearMapAsModule _ _)
  change Nonempty (pointModule τ ≃ₗ[R] pointModule σ) ↔ _
  exact ⟨fun ⟨e⟩ ↦ ⟨E.symm e.toLinearMap, e.bijective⟩,
    fun ⟨f, hf⟩ ↦ ⟨LinearEquiv.ofBijective (E f) hf⟩⟩

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

private def pointModuleOrderIso (hA : AlgebraicPointsSeparate A)
    (c : RationalRepresentation A₀ V) :=
  (pointSubrepresentationOrderIso hA c).trans Subrepresentation.subrepresentationSubmoduleOrderIso

private theorem pointModuleOrderIso_isotypic (hA : AlgebraicPointsSeparate A)
    (c : RationalRepresentation A₀ V) (τ : CompactType A₀) :
    pointModuleOrderIso hA c (τ.isotypicComodule c) =
      isotypicComponent R (pointRepresentation c).asModule (pointModule τ) := by
  let := τ.simple.1
  let := pointRepresentation_irreducible hA τ.action τ.simple.2
  rw [← isotypicSubrepresentation_asSubmodule (pointRepresentation τ.action) (pointRepresentation c)]
  apply congrArg Subrepresentation.asSubmodule
  apply Subrepresentation.toSubmodule_injective
  change (τ.isotypicComodule c).toSubmodule = ClassicalFPP.isotypic _ _
  rw [isotypicComodule_toSubmodule]
  exact ((restriction_isotypic (MonoidHom.id _) (fun a b h ↦ hA a b fun p ↦ h (WithConv.toConv p))
    τ.action c).trans (τ.evaluation_range c)).symm

/-- The full rational isotypic subspaces, indexed by isomorphism classes of rational
compact types, form an internal algebraic direct sum. Absent types have zero summand. -/
theorem isotypic_isInternal (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    (c : RationalRepresentation A₀ V) :
    DirectSum.IsInternal (fun t : Quotient (isomorphismSetoid A₀) ↦ t.out.isotypic c) := by
  classical
  let := c
  let I := Quotient (isomorphismSetoid A₀)
  let M := (pointRepresentation c).asModule
  let D (t : I) := isotypicComponent R M (pointModule t.out)
  let E := pointModuleOrderIso hA c
  have hE (τ : CompactType A₀) := pointModuleOrderIso_isotypic hA c τ
  have hs (t : I) : IsSimpleModule R (pointModule t.out) := by
    let := t.out.simple.1
    let := pointRepresentation_irreducible hA t.out.action t.out.simple.2
    infer_instance
  have hD : iSupIndep D := by
    apply independent_isotypicComponents (M := M) (fun t : I ↦ pointModule t.out)
    intro i j e
    rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound ⟨e⟩
  let G := Submodule.orderIsoMapComap (pointRepresentation c).asModuleEquiv
  have hG (t : I) : G ((D t).restrictScalars ℂ) = t.out.isotypic c := by
    rw [← isotypicComodule_toSubmodule, ← show E (t.out.isotypicComodule c) = D t from hE _]
    ext v
    exact ⟨fun ⟨w, hw, he⟩ ↦ he ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · have h : iSupIndep (fun t : I ↦ (D t).restrictScalars ℂ) := by
      intro t
      apply disjoint_iff.mpr
      simpa only [Submodule.restrictScalars_inf, Submodule.restrictScalars_iSup,
        Submodule.restrictScalars_bot] using
        congrArg (Submodule.restrictScalars ℂ) (disjoint_iff.mp (hD t))
    simpa only [Function.comp_def, hG] using h.map_orderIso G
  · rw [← top_le_iff, ← iSup_isotypic_eq_top c hred]
    refine iSup_le fun τ ↦ ?_
    let t : I := Quotient.mk (isomorphismSetoid A₀) τ
    obtain ⟨e⟩ : Nonempty (pointModule t.out ≃ₗ[R] pointModule τ) :=
      Quotient.mk_out (s := isomorphismSetoid A₀) τ
    have he : t.out.isotypicComodule c = τ.isotypicComodule c := E.injective <|
      (hE t.out).trans (e.isotypicComponent_eq.trans (hE τ).symm)
    have he' := congrArg TauCeti.Subcomodule.toSubmodule he
    simp only [isotypicComodule_toSubmodule] at he'
    exact he' ▸ le_iSup (fun j : I ↦ j.out.isotypic c) t

end CompactType

section IsotypicAssembly

namespace CompactType

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  {V W U : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "J" => Quotient (isomorphismSetoid A₀)

/-- A rational intertwiner carries the full isotypic space into the
space of the same type. -/
theorem map_mem_isotypic (τ : CompactType A₀) {c : RationalRepresentation A₀ V}
    {d : RationalRepresentation A₀ W} (f : V →ₗ[ℂ] W)
    (hf : f.rTensor A ∘ₗ c.coact = d.coact ∘ₗ f) {v : V} (hv : v ∈ τ.isotypic c) :
    f v ∈ τ.isotypic d := by
  letI := τ.action
  letI := c
  letI := d
  let F : TauCeti.Comodule.Hom ℂ A V W := ⟨f, hf⟩
  have h : τ.isotypic c ≤ (τ.isotypic d).comap f := by
    apply iSup_le
    intro a x hx
    obtain ⟨y, rfl⟩ := hx
    exact (le_iSup (fun b : TauCeti.Comodule.Hom ℂ A (Fin τ.dim → ℂ) W ↦
      LinearMap.range b.toLinearMap) (F.comp a)) ⟨y, rfl⟩
  exact h hv

/-- Assemble linear maps defined on the compact isotypic summands.
The direct sum here is the algebraic direct sum. -/
def assembleIsotypic (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    (c : RationalRepresentation A₀ V)
    (f : ∀ i : J, i.out.isotypic c →ₗ[ℂ] U) : V →ₗ[ℂ] U := by
  classical
  let E := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i : J ↦ i.out.isotypic c))
    (isotypic_isInternal hA hred c)
  exact (DirectSum.toModule ℂ J U f).comp E.symm.toLinearMap

@[simp]
theorem assembleIsotypic_apply_coe (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    (c : RationalRepresentation A₀ V)
    (f : ∀ i : J, i.out.isotypic c →ₗ[ℂ] U) (i : J) (x : i.out.isotypic c) :
    assembleIsotypic hA hred c f x = f i x := by
  classical
  let E := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i : J ↦ i.out.isotypic c))
    (isotypic_isInternal hA hred c)
  have e : E.symm (x : V) = DirectSum.lof ℂ J (fun i : J ↦ i.out.isotypic c) i x := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_lof (fun i : J ↦ i.out.isotypic c) i x).symm
  change (DirectSum.toModule ℂ J U f) (E.symm (x : V)) = _
  rw [e, DirectSum.toModule_lof]

theorem linearMap_ext_isotypic (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    (c : RationalRepresentation A₀ V) {f g : V →ₗ[ℂ] U}
    (h : ∀ (i : J) (x : i.out.isotypic c), f x = g x) : f = g := by
  classical
  let E := DirectSum.coeLinearMap (fun i : J ↦ i.out.isotypic c)
  have he : f.comp E = g.comp E := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, E, DirectSum.coeLinearMap_lof, h]
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (isotypic_isInternal hA hred c).2 v
  exact LinearMap.congr_fun he x

/-- The projection onto a full isotypic summand in the algebraic
decomposition of the rational representation. -/
def isotypicProjection (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    (c : RationalRepresentation A₀ V) (i : J) : V →ₗ[ℂ] i.out.isotypic c := by
  classical
  let E := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun j : J ↦ j.out.isotypic c))
    (isotypic_isInternal hA hred c)
  exact (DirectSum.component ℂ J (fun j : J ↦ j.out.isotypic c) i).comp E.symm.toLinearMap

theorem isotypicProjection_restrict (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    (c : RationalRepresentation A₀ V)
    (i j : J) (x : j.out.isotypic c) :
    (isotypicProjection hA hred c i x : V) = if i = j then x else 0 := by
  classical
  let E := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun j : J ↦ j.out.isotypic c))
    (isotypic_isInternal hA hred c)
  have e : E.symm (x : V) = DirectSum.lof ℂ J (fun j : J ↦ j.out.isotypic c) j x := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_lof (fun j : J ↦ j.out.isotypic c) j x).symm
  change ((DirectSum.component ℂ J (fun j : J ↦ j.out.isotypic c) i)
    (E.symm (x : V)) : V) = _
  rw [e]
  by_cases hij : i = j
  · subst j
    simp [DirectSum.component.lof_self]
  · simp [DirectSum.component.of, hij, Ne.symm hij]

/-- A map preserving each summand commutes with the canonical projections. -/
theorem isotypicProjection_of_preserving (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    {c : RationalRepresentation A₀ V}
    {d : RationalRepresentation A₀ W} (f : V →ₗ[ℂ] W)
    (hf : ∀ (j : J) (v : V), v ∈ j.out.isotypic c → f v ∈ j.out.isotypic d)
    (i : J) (v : V) :
    (isotypicProjection hA hred d i (f v) : W) = f (isotypicProjection hA hred c i v) := by
  classical
  let pc : (i.out.isotypic c) →ₗ[ℂ] V := (i.out.isotypic c).subtype
  let pd : (i.out.isotypic d) →ₗ[ℂ] W := (i.out.isotypic d).subtype
  let ec : V →ₗ[ℂ] i.out.isotypic c := isotypicProjection hA hred c i
  let ed : W →ₗ[ℂ] i.out.isotypic d := isotypicProjection hA hred d i
  let p : V →ₗ[ℂ] V := pc.comp ec
  let q : W →ₗ[ℂ] W := pd.comp ed
  have h : q.comp f = f.comp p := by
    apply linearMap_ext_isotypic hA hred c
    intro j x
    have hx : f x ∈ j.out.isotypic d := hf j x x.property
    change (isotypicProjection hA hred d i (f x) : W) = f (isotypicProjection hA hred c i x)
    rw [isotypicProjection_restrict hA hred d i j ⟨f x, hx⟩, isotypicProjection_restrict]
    split <;> simp
  exact LinearMap.congr_fun h v

/-- An intertwiner commutes with the canonical isotypic projections. -/
theorem isotypicProjection_natural (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    {c : RationalRepresentation A₀ V} {d : RationalRepresentation A₀ W}
    (f : V →ₗ[ℂ] W) (hf : f.rTensor A ∘ₗ c.coact = d.coact ∘ₗ f) (i : J) (v : V) :
    (isotypicProjection hA hred d i (f v) : W) = f (isotypicProjection hA hred c i v) :=
  isotypicProjection_of_preserving hA hred f (fun j _ ↦ map_mem_isotypic j.out f hf) i v

end CompactType

end IsotypicAssembly

end ClassicalFPP
