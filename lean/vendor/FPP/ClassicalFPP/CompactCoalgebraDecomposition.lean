import ClassicalFPP.RationalSemisimple
import SharedGK.RationalRepresentations.MatrixCoefficientMap
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Subcoalgebra
import TauCeti.Algebra.Coalgebra.Comodule.Regular
import Mathlib.Algebra.Module.Submodule.RestrictScalars

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open WithConv TauCeti.Comodule
open scoped MonoidAlgebra TensorProduct

namespace ClassicalFPP.RationalComodule

universe u

variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]

/-- An internal decomposition of a coordinate coalgebra into finite
subcoalgebras, with a specified summand for the trivial representation. -/
structure FiniteCoalgebraDecomposition (B : Type u) [CommRing B] [HopfAlgebra ℂ B] where
  Index : Type u
  decidable : DecidableEq Index
  summand : Index → TauCeti.Subcoalgebra ℂ B
  internal : letI := decidable
    DirectSum.IsInternal fun i ↦ (summand i).toSubmodule
  finite : ∀ i, FiniteDimensional ℂ (summand i).toSubmodule
  trivial : Index
  trivial_eq : (summand trivial).toSubmodule = ℂ ∙ (1 : B)

local notation "Γ" => WithConv (B →ₐ[ℂ] ℂ)
local notation "PointRing" => ℂ[Γ]
local notation "reg" => (inferInstance : TauCeti.Comodule ℂ B B)
local notation "ρ" => pointRepresentation (reg)
local notation "RegularModule" => (ρ).asModule

variable (hB : AlgebraicPointsSeparate B)

private def pointLinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ B V) :
    letI := c
    Hom ℂ B V B ≃ₗ[ℂ] ((pointRepresentation c).asModule →ₗ[PointRing] RegularModule) :=
  (pointHomEquiv hB c (reg)).trans
    (Representation.IntertwiningMap.equivLinearMapAsModule (pointRepresentation c) (ρ))

private theorem coefficient_eq_of_map_to_regular
    {V : Type*} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
    (f : Hom ℂ B V B) (v : V) :
    matrixCoefficient (C := B) ((Coalgebra.counit (R := ℂ) (A := B)).comp f.toLinearMap) v =
      f v :=
  (matrixCoefficient_map f (Coalgebra.counit (R := ℂ) (A := B)) v).symm.trans
    (matrixCoefficient_counit_self (R := ℂ) (f v))

private theorem coefficientSubmodule_eq_isotypic_of_embedding
    {V : Type*} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B V)
    [IsSimpleModule PointRing (pointRepresentation c).asModule]
    (f : letI := c; Hom ℂ B V B) (hf : Function.Injective f) :
    letI := c
    matrixCoefficientSubmodule (R := ℂ) (C := B) (M := V) =
      (isotypicComponent PointRing RegularModule (pointLinear hB c f).range).restrictScalars ℂ := by
  letI := c
  let f₀ := pointLinear hB c f
  let S := f₀.range
  let E := LinearEquiv.ofInjective f₀ (show Function.Injective f₀ from hf)
  apply le_antisymm
  · rw [matrixCoefficientSubmodule]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨φ, v⟩, rfl⟩
    let g := pointLinear hB c (matrixCoefficientHom (B := B) φ)
    change g v ∈ isotypicComponent PointRing RegularModule S
    rcases g.injective_or_eq_zero with hin | hzero
    · let F := LinearEquiv.ofInjective g hin
      have hr : g.range ≤ isotypicComponent PointRing RegularModule S :=
        le_sSup ⟨F.symm.trans E⟩
      exact hr ⟨v, rfl⟩
    · rw [hzero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  · rw [isotypicComponent, Submodule.restrictScalars_sSup]
    apply sSup_le
    rintro _ ⟨W, ⟨e⟩, rfl⟩
    intro x hx
    let g := W.subtype.comp (e.symm.toLinearMap.comp E.toLinearMap)
    let f' := (pointLinear hB c).symm g
    let v := E.symm (e (⟨x, hx⟩ : W))
    have hv : f' v = x := by
      change ((e.symm (E v) : W) : RegularModule) = x
      rw [E.apply_symm_apply, e.symm_apply_apply]
    rw [← hv, ← coefficient_eq_of_map_to_regular f' v]
    exact matrixCoefficient_mem_submodule _ _

include hB in
private theorem exists_coalgebra_for_isotypicComponent (S : isotypicComponents PointRing RegularModule) :
    ∃ D : TauCeti.Subcoalgebra ℂ B,
      D.toSubmodule = S.val.restrictScalars ℂ ∧ FiniteDimensional ℂ D.toSubmodule := by
  obtain ⟨W, hW, hS⟩ := S.property
  letI := hW
  let w := (pointSubrepresentationOrderIso hB (reg)).symm
    (Subrepresentation.ofSubmodule' W)
  letI := w.instComodule
  letI : Module.Finite ℂ w := point_simpleSubmodule_finite hB (reg) W
  let f := w.subtype
  let f₀ := pointLinear hB w.instComodule f
  have hf₀ : Function.Injective f₀ := Subtype.val_injective
  have hW₀ : f₀.range = W := by
    ext x
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  letI : IsSimpleModule PointRing f₀.range := hW₀.symm ▸ hW
  letI : IsSimpleModule PointRing (pointRepresentation w.instComodule).asModule :=
    IsSimpleModule.congr (LinearEquiv.ofInjective f₀ hf₀)
  refine ⟨matrixCoefficientSubcoalgebra (R := ℂ) (C := B) (M := w), ?_, inferInstance⟩
  rw [matrixCoefficientSubcoalgebra_toSubmodule,
    coefficientSubmodule_eq_isotypic_of_embedding hB w.instComodule f Subtype.val_injective, hW₀, hS]

include hB in
private theorem exists_isotypicComponent_trivial :
    ∃ S : isotypicComponents PointRing RegularModule, S.val.restrictScalars ℂ = ℂ ∙ (1 : B) := by
  let c := TauCeti.Comodule.trivial (R := ℂ) (C := B) (M := ℂ)
  letI := c
  let f := Hom.trivialToRegular (R := ℂ) (C := B)
  have hf : Function.Injective f := by
    intro a b he
    have h (z : ℂ) : f z = algebraMap ℂ B z := Hom.trivialToRegular_apply z
    rw [h, h] at he
    simpa only [Bialgebra.counit_algebraMap] using
      congrArg (Coalgebra.counit (R := ℂ) (A := B)) he
  have hs : ∀ V : TauCeti.Subcomodule ℂ B ℂ, V = ⊥ ∨ V = ⊤ := by
    letI : IsSimpleOrder (Submodule ℂ ℂ) := (isSimpleModule_iff ℂ ℂ).mp inferInstance
    intro V
    rcases eq_bot_or_eq_top V.toSubmodule with h | h
    · exact Or.inl (TauCeti.Subcomodule.toSubmodule_eq_bot.mp h)
    · exact Or.inr (TauCeti.Subcomodule.toSubmodule_eq_top.mp h)
  letI : Representation.IsIrreducible (pointRepresentation c) :=
    pointRepresentation_irreducible hB c hs
  let f₀ := pointLinear hB c f
  let S₀ := f₀.range
  letI : IsSimpleModule PointRing S₀ :=
    IsSimpleModule.congr (LinearEquiv.ofInjective f₀ (show Function.Injective f₀ from hf)).symm
  let S : isotypicComponents PointRing RegularModule :=
    ⟨isotypicComponent PointRing RegularModule S₀, S₀, inferInstance, rfl⟩
  refine ⟨S, ?_⟩
  change (isotypicComponent PointRing RegularModule S₀).restrictScalars ℂ = ℂ ∙ (1 : B)
  rw [← coefficientSubmodule_eq_isotypic_of_embedding hB c f hf]
  apply le_antisymm
  · rw [matrixCoefficientSubmodule]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨φ, v⟩, rfl⟩
    change matrixCoefficient (C := B) φ v ∈ ℂ ∙ (1 : B)
    rw [matrixCoefficient_trivial]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (1 : B))
  · rw [Submodule.span_singleton_le_iff_mem]
    simpa only [matrixCoefficient_trivial, LinearMap.id_apply, one_smul] using
      (matrixCoefficient_mem_submodule (C := B) (LinearMap.id (R := ℂ)) (1 : ℂ))

include hB in
/-- For a point-separated linearly reductive group, the coalgebra of
regular functions is the internal direct sum of its finite coefficient
coalgebras, including the trivial summand. -/
theorem nonempty_finiteCoalgebraDecomposition
    (hred : IsLinearlyReductive.{u} B) : Nonempty (FiniteCoalgebraDecomposition B) := by
  classical
  let J := isotypicComponents PointRing RegularModule
  let D (j : J) := Classical.choose (exists_coalgebra_for_isotypicComponent hB j)
  have hD (j : J) : (D j).toSubmodule = j.val.restrictScalars ℂ :=
    (Classical.choose_spec (exists_coalgebra_for_isotypicComponent hB j)).1
  have hfin (j : J) : FiniteDimensional ℂ (D j).toSubmodule :=
    (Classical.choose_spec (exists_coalgebra_for_isotypicComponent hB j)).2
  letI : IsSemisimpleModule PointRing RegularModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule (ρ)).mp
      (pointRepresentation_semisimple hB hred (reg))
  have hi : iSupIndep (fun j : J ↦ j.val) :=
    (sSupIndep_iff _).mp (sSupIndep_isotypicComponents PointRing RegularModule)
  have ht : (⨆ j : J, j.val) = ⊤ :=
    (sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents PointRing RegularModule)
  have hind : iSupIndep (fun j : J ↦ (D j).toSubmodule) := by
    intro j
    change Disjoint (D j).toSubmodule (⨆ k, ⨆ (_ : k ≠ j), (D k).toSubmodule)
    simp only [hD, ← Submodule.restrictScalars_iSup]
    rw [Submodule.disjoint_restrictScalars_iff]
    exact hi j
  have htop : (⨆ j : J, (D j).toSubmodule) = ⊤ := by
    simpa only [hD, Submodule.restrictScalars_iSup, Submodule.restrictScalars_top] using
      congrArg (Submodule.restrictScalars ℂ) ht
  obtain ⟨j, hj⟩ := exists_isotypicComponent_trivial hB
  exact ⟨⟨J, inferInstance, D,
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop, hfin,
    j, (hD j).trans hj⟩⟩

end ClassicalFPP.RationalComodule
