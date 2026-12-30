import SharedGK.Modules.Basic
import ClassicalFPP.RationalTensorMaps
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedModule

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups TauCeti.Comodule

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  (k : LieSubalgebra ℂ g) (σ : k →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private def generatorRelation : k ⊗[ℂ] V →ₗ[ℂ] U ⊗[ℂ] V :=
  TensorProduct.map ((ι : g →ₗ⁅ℂ⁆ U).toLinearMap.comp k.incl.toLinearMap) LinearMap.id -
    (TensorProduct.mk ℂ U V 1).comp (TensorProduct.lift σ.toLinearMap)

private def relationLinear : U ⊗[ℂ] (k ⊗[ℂ] V) →ₗ[U] U ⊗[ℂ] V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦ a • generatorRelation k σ
      map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ mul_smul _ _ _ }

private theorem relationLinear_tmul (a : U) (x : k) (v : V) :
    relationLinear k σ (a ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] v)) =
      a • (ι (x : g) ⊗ₜ[ℂ] v - (1 : U) ⊗ₜ[ℂ] σ x v) := rfl

private theorem relationLinear_range :
    LinearMap.range (relationLinear k σ) = compactLieInductionRelations k σ := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t u ht hu => rw [TensorProduct.tmul_add, map_add]; exact add_mem ht hu
      | tmul x v =>
        rw [relationLinear_tmul]
        exact (compactLieInductionRelations k σ).smul_mem a (Submodule.subset_span ⟨x, v, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, v, rfl⟩
    exact ⟨(1 : U) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] v), by rw [relationLinear_tmul, one_smul]⟩


/-- A linear map satisfying the balancing identities factors through
the enveloping induction quotient. -/
theorem relations_le_ker_of_balanced {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : U ⊗[ℂ] V →ₗ[ℂ] W)
    (hf : ∀ (a : U) (X : k) (v : V),
      f ((a * ι (X : g)) ⊗ₜ[ℂ] v) = f (a ⊗ₜ[ℂ] σ X v)) :
    (compactLieInductionRelations k σ).restrictScalars ℂ ≤ LinearMap.ker f := by
  intro w hw
  change w ∈ compactLieInductionRelations k σ at hw
  rw [← relationLinear_range k σ] at hw
  obtain ⟨t, rfl⟩ := hw
  apply LinearMap.mem_ker.mpr
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul a t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, add_zero]
    | tmul X v =>
      rw [relationLinear_tmul, smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_one, map_sub, hf, sub_self]

variable {B : Type*} [CommRing B] [Bialgebra ℂ B]
  (c : TauCeti.Comodule ℂ B g) (hc : EnvelopingCoaction.PreservesBracket c)
  (d : TauCeti.Comodule ℂ B k) (e : TauCeti.Comodule ℂ B V)

local notation "Hom" => TauCeti.Comodule.Hom ℂ B

variable
  (hd : (k.incl.toLinearMap.rTensor B).comp d.coact = c.coact.comp k.incl.toLinearMap)
  (he : letI := d; letI := e
    (TensorProduct.lift σ.toLinearMap).rTensor B ∘ₗ (tensor ℂ B k V).coact =
      e.coact.comp (TensorProduct.lift σ.toLinearMap))

private theorem unit_fixed :
    (EnvelopingCoaction.comodule c hc).coact (1 : U) = (1 : U) ⊗ₜ[ℂ] (1 : B) := by
  change EnvelopingCoaction.algebraMap c hc 1 = _
  rw [map_one, Algebra.TensorProduct.one_def]

private def rawRelationHom :
    letI := d; letI := e; letI := EnvelopingCoaction.comodule c hc
    letI := tensor ℂ B k V; letI := tensor ℂ B U V
    Hom (k ⊗[ℂ] V) (U ⊗[ℂ] V) := by
  let _ := d
  let _ := c
  let _ := e
  let _ := EnvelopingCoaction.comodule c hc
  let _ := tensor ℂ B k V
  let _ := tensor ℂ B U V
  let i : Hom k g := ⟨k.incl.toLinearMap, hd⟩
  let a : Hom (k ⊗[ℂ] V) V := ⟨TensorProduct.lift σ.toLinearMap, he⟩
  let J : Hom V (U ⊗[ℂ] V) := RationalComodule.insertFixed 1 (unit_fixed c hc)
  exact (Hom.tensorMap ((EnvelopingCoaction.generatorHom c hc).comp i) (Hom.id ℂ B V)) +
    (-1 : ℂ) • (J.comp a)

private theorem rawRelationHom_apply (x : k) (v : V) :
    rawRelationHom k σ c hc d e hd he (x ⊗ₜ[ℂ] v) =
      ι (x : g) ⊗ₜ[ℂ] v - (1 : U) ⊗ₜ[ℂ] σ x v := by
  change (ι (x : g) ⊗ₜ[ℂ] v) + (-1 : ℂ) • ((1 : U) ⊗ₜ[ℂ] σ x v) = _
  rw [neg_one_smul, sub_eq_add_neg]

private def relationHom :
    letI := d; letI := e; letI := EnvelopingCoaction.comodule c hc
    letI := tensor ℂ B k V; letI := tensor ℂ B U V
    letI := tensor ℂ B U (k ⊗[ℂ] V)
    Hom (U ⊗[ℂ] (k ⊗[ℂ] V)) (U ⊗[ℂ] V) := by
  let _ := d
  let _ := e
  let _ := EnvelopingCoaction.comodule c hc
  let _ := tensor ℂ B k V
  let _ := tensor ℂ B U V
  let _ := tensor ℂ B U (k ⊗[ℂ] V)
  let _ := tensor ℂ B U (U ⊗[ℂ] V)
  exact (EnvelopingCoaction.freeAction c hc e).comp
    (Hom.tensorMap (Hom.id ℂ B U) (rawRelationHom k σ c hc d e hd he))

private theorem relationHom_tmul (a : U) (x : k) (v : V) :
    relationHom k σ c hc d e hd he (a ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] v)) =
      relationLinear k σ (a ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] v)) := by
  change EnvelopingCoaction.freeAction c hc e
    (a ⊗ₜ[ℂ] rawRelationHom k σ c hc d e hd he (x ⊗ₜ[ℂ] v)) = _
  rw [EnvelopingCoaction.freeAction_tmul, rawRelationHom_apply, relationLinear_tmul]

set_option maxHeartbeats 850000 in
/-- The balancing relations form a rational submodule of the free
enveloping module, as the image of the equivariant relation map. -/
def relationSubcomodule :
    letI := e; letI := EnvelopingCoaction.comodule c hc; letI := tensor ℂ B U V
    TauCeti.Subcomodule ℂ B (U ⊗[ℂ] V) := by
  let _ := d
  let _ := e
  let _ := EnvelopingCoaction.comodule c hc
  let _ := tensor ℂ B k V
  let _ := tensor ℂ B U V
  let _ := tensor ℂ B U (k ⊗[ℂ] V)
  let f := relationHom k σ c hc d e hd he
  have hf : f.toLinearMap = (relationLinear k σ).restrictScalars ℂ := by
    apply TensorProduct.ext'
    intro a t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy
    | tmul x v => exact relationHom_tmul k σ c hc d e hd he a x v
  let S := Hom.range f
  have hs : S.toSubmodule = (compactLieInductionRelations k σ).restrictScalars ℂ := by
    change (Hom.range f).toSubmodule = _
    rw [Hom.range_toSubmodule, hf, LinearMap.range_restrictScalars, relationLinear_range]
  refine TauCeti.Subcomodule.ofSubmodule ((compactLieInductionRelations k σ).restrictScalars ℂ) ?_
  rw [← hs]
  intro m hm
  exact S.coact_mem hm

set_option maxHeartbeats 850000 in
/-- The balanced enveloping quotient with its induced rational coaction. -/
@[implicit_reducible] def coaction : TauCeti.Comodule ℂ B (compactLieInducedModule k σ) :=
  letI := e
  letI := EnvelopingCoaction.comodule c hc
  letI := tensor ℂ B U V
  RationalComodule.quotient (relationSubcomodule k σ c hc d e hd he)

/-- Projection from the free enveloping module is equivariant. -/
def quotientHom :
    letI := e; letI := EnvelopingCoaction.comodule c hc; letI := tensor ℂ B U V
    letI := coaction k σ c hc d e hd he
    Hom (U ⊗[ℂ] V) (compactLieInducedModule k σ) :=
  letI := e
  letI := EnvelopingCoaction.comodule c hc
  letI := tensor ℂ B U V
  RationalComodule.quotientMap (relationSubcomodule k σ c hc d e hd he)

@[simp] theorem quotientHom_apply (w : U ⊗[ℂ] V) :
    quotientHom k σ c hc d e hd he w = (compactLieInductionRelations k σ).mkQ w := rfl

/-- The canonical inclusion of the inducing vectors is equivariant. -/
theorem generator_rational :
    (compactLieInducedGenerator k σ).rTensor B ∘ₗ e.coact =
      (coaction k σ c hc d e hd he).coact.comp (compactLieInducedGenerator k σ) := by
  let _ := e
  let _ := EnvelopingCoaction.comodule c hc
  let _ := tensor ℂ B U V
  let J : Hom V (U ⊗[ℂ] V) := RationalComodule.insertFixed 1 (unit_fixed c hc)
  let _ := coaction k σ c hc d e hd he
  exact ((quotientHom k σ c hc d e hd he).comp J).map_coact

end ClassicalFPP.RationalInduction
