import ClassicalFPP.FirstLevel
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open scoped TensorProduct MonoidAlgebra
open Representation Langlands.RealCoveringGroups

namespace ClassicalFPP

variable {G F V : Type*} [Group G] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] (δ : Representation ℂ G F) (ρ : Representation ℂ G V)

/-- The multiplicity space carries the trivial action in isotypic evaluation. -/
def isotypicEvaluationIntertwiner :
    ((Representation.trivial ℂ G (δ.IntertwiningMap ρ)).tprod δ).IntertwiningMap ρ :=
  ⟨multiplicityEvaluation δ ρ, fun g ↦ by
    apply TensorProduct.ext'
    intro f v
    exact f.isIntertwining _ _ g v⟩

abbrev isotypicSubrepresentation : Subrepresentation ρ :=
  (isotypicEvaluationIntertwiner δ ρ).range

private def isotypicInclusion :
    (isotypicSubrepresentation δ ρ).toRepresentation.IntertwiningMap ρ :=
  ⟨(isotypicSubrepresentation δ ρ).toSubmodule.subtype, fun _ ↦ rfl⟩

/-- A map from the fixed type already has image in its full isotypic subspace. -/
def isotypicMultiplicityEquiv :
    δ.IntertwiningMap (isotypicSubrepresentation δ ρ).toRepresentation ≃ₗ[ℂ]
      δ.IntertwiningMap ρ :=
  LinearEquiv.ofBijective (IntertwiningMap.llcomp δ _ ρ (isotypicInclusion δ ρ))
    ⟨fun _f _g h ↦ IntertwiningMap.ext <| LinearMap.ext fun v ↦
        Subtype.ext (DFunLike.congr_fun h v),
      fun f ↦ ⟨⟨f.toLinearMap.codRestrict _ (fun v ↦ ⟨f ⊗ₜ[ℂ] v, rfl⟩),
        fun g ↦ LinearMap.ext fun v ↦ Subtype.ext (f.isIntertwining _ _ g v)⟩, rfl⟩⟩

private theorem isotypicEvaluation_surjective :
    Function.Surjective (multiplicityEvaluation δ (isotypicSubrepresentation δ ρ).toRepresentation) := by
  intro v
  obtain ⟨t, ht⟩ := v.property
  let E := TensorProduct.congr (isotypicMultiplicityEquiv δ ρ).symm (LinearEquiv.refl ℂ F)
  refine ⟨E t, Subtype.ext (?_ : _ = v.val)⟩
  rw [← ht]
  clear ht v
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    change ((isotypicMultiplicityEquiv δ ρ).symm f u).val = f u
    exact DFunLike.congr_fun ((isotypicMultiplicityEquiv δ ρ).apply_symm_apply f) u
  | add x y hx hy => simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hx hy

/-- Finite multiplicity and irreducibility identify tensor evaluation with the full isotypic space. -/
def finiteIsotypicEvaluationEquiv [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ (δ.IntertwiningMap ρ)] [Representation.IsIrreducible δ] :
    δ.IntertwiningMap ρ ⊗[ℂ] F ≃ₗ[ℂ] isotypic δ ρ := by
  let S := isotypicSubrepresentation δ ρ
  let ev : δ.IntertwiningMap ρ ⊗[ℂ] F →ₗ[ℂ] S.toSubmodule :=
    (multiplicityEvaluation δ ρ).rangeRestrict
  have hs : Function.Surjective ev := LinearMap.surjective_rangeRestrict _
  letI : FiniteDimensional ℂ S.toSubmodule := Module.Finite.of_surjective ev hs
  have hiso := isotypic_of_multiplicityEvaluation_surjective δ S.toRepresentation
    (isotypicEvaluation_surjective δ ρ)
  letI : IsSemisimpleModule ℂ[G] S.toRepresentation.asModule :=
    isSemisimpleModule_of_multiplicityEvaluation_surjective δ S.toRepresentation
      (isotypicEvaluation_surjective δ ρ)
  have hd : Module.finrank ℂ (δ.IntertwiningMap ρ ⊗[ℂ] F) = Module.finrank ℂ S.toSubmodule := by
    rw [(TensorProduct.congr (isotypicMultiplicityEquiv δ ρ).symm (LinearEquiv.refl ℂ F)).finrank_eq]
    exact finrank_multiplicity_tensor_of_isotypic δ S.toRepresentation hiso
  exact LinearEquiv.ofBijective ev
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩

@[simp] theorem finiteIsotypicEvaluationEquiv_tmul [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ (δ.IntertwiningMap ρ)] [Representation.IsIrreducible δ]
    (f : δ.IntertwiningMap ρ) (v : F) :
    (finiteIsotypicEvaluationEquiv δ ρ (f ⊗ₜ[ℂ] v) : V) = f v := rfl

private def evaluationOnMultiplicitySubspace (P : Submodule ℂ (δ.IntertwiningMap ρ)) :
    ((Representation.trivial ℂ G P).tprod δ).IntertwiningMap ρ :=
  ⟨(multiplicityEvaluation δ ρ).comp (P.subtype.rTensor F), fun g ↦ by
    apply TensorProduct.ext'
    intro f v
    exact f.val.isIntertwining _ _ g v⟩

/-- Evaluation on a finite-dimensional irreducible type is injective even at infinite multiplicity. -/
theorem multiplicityEvaluation_injective [FiniteDimensional ℂ F]
    [Representation.IsIrreducible δ] : Function.Injective (multiplicityEvaluation δ ρ) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  change z = 0
  obtain ⟨P, hP, hmem⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    ({z} : Set (δ.IntertwiningMap ρ ⊗[ℂ] F)) (Set.finite_singleton z)
  let := hP
  obtain ⟨t, ht⟩ := hmem (Set.mem_singleton z)
  let ev := evaluationOnMultiplicitySubspace δ ρ P
  let S := ev.range
  let : FiniteDimensional ℂ S.toSubmodule :=
    Module.Finite.of_surjective ev.toLinearMap.rangeRestrict
      ev.toLinearMap.surjective_rangeRestrict
  let q : P →ₗ[ℂ] δ.IntertwiningMap S.toRepresentation :=
    { toFun := fun f ↦
        ⟨f.val.toLinearMap.codRestrict S.toSubmodule (fun u ↦ ⟨f ⊗ₜ[ℂ] u, rfl⟩),
          fun g ↦ LinearMap.ext fun u ↦ Subtype.ext (f.val.isIntertwining _ _ g u)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hq : Function.Injective q := by
    intro f g h
    apply Subtype.ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro u
    exact congrArg Subtype.val (DFunLike.congr_fun h u)
  have he : (multiplicityEvaluation δ S.toRepresentation).comp (q.rTensor F) =
      ev.toLinearMap.rangeRestrict := by
    apply TensorProduct.ext'
    intro f u
    rfl
  have hzero : ev.toLinearMap.rangeRestrict t = 0 := by
    apply Subtype.ext
    change multiplicityEvaluation δ ρ (P.subtype.rTensor F t) = 0
    rw [ht]
    exact hz
  have hqt : q.rTensor F t = 0 := by
    apply (finiteIsotypicEvaluationEquiv δ S.toRepresentation).injective
    apply Subtype.ext
    change multiplicityEvaluation δ S.toRepresentation (q.rTensor F t) =
      multiplicityEvaluation δ S.toRepresentation 0
    rw [map_zero]
    exact (LinearMap.congr_fun he t).trans hzero
  have ht0 : t = 0 := (Module.Flat.rTensor_preserves_injective_linearMap (M := F) q hq)
    (by simpa only [map_zero] using hqt)
  rw [← ht, ht0, map_zero]

/-- Isotypic evaluation for arbitrary multiplicities. -/
def isotypicEvaluationEquiv [FiniteDimensional ℂ F] [Representation.IsIrreducible δ] :
    δ.IntertwiningMap ρ ⊗[ℂ] F ≃ₗ[ℂ] isotypic δ ρ :=
  LinearEquiv.ofInjective _ (multiplicityEvaluation_injective δ ρ)

/-- Injectivity on the multiplicity of an irreducible finite-dimensional
type gives injectivity on the entire isotypic space. -/
theorem isotypic_injOn_of_multiplicity_injective
    [FiniteDimensional ℂ F] [Representation.IsIrreducible δ]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W)
    (T : ρ.IntertwiningMap σ)
    (hT : Function.Injective (IntertwiningMap.llcomp δ ρ σ T)) :
    Set.InjOn T (isotypic δ ρ) := by
  let M := IntertwiningMap.llcomp δ ρ σ T
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := F) M hT
  have he : T.toLinearMap.comp (multiplicityEvaluation δ ρ) =
      (multiplicityEvaluation δ σ).comp (M.rTensor F) := by
    apply TensorProduct.ext'
    intro f v
    rfl
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have hm (z : δ.IntertwiningMap ρ ⊗[ℂ] F) :
      T (multiplicityEvaluation δ ρ z) = multiplicityEvaluation δ σ (M.rTensor F z) :=
    LinearMap.congr_fun he z
  rw [hm, hm] at hxy
  rw [h ((multiplicityEvaluation_injective δ σ) hxy)]



end ClassicalFPP
