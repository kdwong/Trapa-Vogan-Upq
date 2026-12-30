import SharedGK.Modules.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

open Module

namespace ClassicalFPP

variable {R X Y T : Type*} [Ring R] [Algebra ℂ R]
  [AddCommGroup X] [Module ℂ X] [Module R X] [IsScalarTower ℂ R X]
  [AddCommGroup Y] [Module R Y]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

/-- Density on one finite-dimensional subspace, with the complex
scalar endomorphism condition made explicit. -/
theorem exists_smul_on_finite_subspace [IsSimpleModule R X]
    (hEnd : ∀ c : End R X, ∃ z : ℂ, ∀ x, c x = z • x)
    (f g : T →ₗ[ℂ] X) (hf : Function.Injective f) :
    ∃ a : R, ∀ t, a • f t = g t := by
  classical
  let e := LinearEquiv.ofInjective f hf
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl f.range
  let p := Submodule.projectionOnto f.range K hK
  let F := g.comp (e.symm.toLinearMap.comp p)
  have hF (t : T) : F (f t) = g t := by
    change g (e.symm (p (f t))) = g t
    rw [show p (f t) = e t from Submodule.projectionOnto_apply_left hK (e t)]
    rw [e.symm_apply_apply]
  let G : End (End R X) X :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := by
        intro c x
        obtain ⟨z, hz⟩ := hEnd c
        change F (c x) = c (F x)
        simp only [hz, map_smul] }
  let b := Module.finBasis ℂ T
  obtain ⟨a, ha⟩ := jacobson_density G (Finset.univ.image (fun i ↦ f (b i)))
  let L : T →ₗ[ℂ] X :=
    { toFun := fun t ↦ a • f t
      map_add' := fun _ _ ↦ by rw [map_add, smul_add]
      map_smul' := fun c t ↦ by
        rw [map_smul, ← algebraMap_smul R c (f t), ← mul_smul,
          (Algebra.commutes c a).symm, mul_smul, algebraMap_smul, RingHom.id_apply] }
  have he : L = g := by
    apply b.ext
    intro i
    exact (ha (f (b i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm.trans (hF (b i))
  exact ⟨a, fun t ↦ LinearMap.congr_fun he t⟩

/-- Density distinguishes nonisomorphic simple modules simultaneously
on prescribed finite sets. -/
theorem exists_smul_id_and_zero_on_finite_sets [IsSimpleModule R X] [IsSimpleModule R Y]
    (h : ¬ Nonempty (X ≃ₗ[R] Y)) (S : Finset X) (T : Finset Y) :
    ∃ a : R, (∀ x ∈ S, a • x = x) ∧ ∀ y ∈ T, a • y = 0 := by
  classical
  have hXY (f : X →ₗ[R] Y) : f = 0 := by
    by_contra hf
    exact h ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)⟩
  have hYX (f : Y →ₗ[R] X) : f = 0 := by
    by_contra hf
    exact h ⟨(LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)).symm⟩
  let p : End (End R (X × Y)) (X × Y) :=
    { toFun := fun z ↦ (z.1, 0)
      map_add' := fun _ _ ↦ Prod.ext rfl (zero_add _).symm
      map_smul' := by
        intro f z
        have h₂ : (f (z.1, 0)).2 = 0 :=
          DFunLike.congr_fun (hXY ((LinearMap.snd R X Y).comp (f.comp (LinearMap.inl R X Y)))) z.1
        have h₁ : (f (0, z.2)).1 = 0 :=
          DFunLike.congr_fun (hYX ((LinearMap.fst R X Y).comp (f.comp (LinearMap.inr R X Y)))) z.2
        have hf : f z = f (z.1, 0) + f (0, z.2) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        change ((f z).1, 0) = f (z.1, 0)
        exact Prod.ext ((congrArg Prod.fst hf).trans (by rw [Prod.fst_add, h₁, add_zero])) h₂.symm }
  let E : Finset (X × Y) := S.image (fun x ↦ (x, 0)) ∪ T.image (fun y ↦ (0, y))
  letI : IsSemisimpleModule R (X × Y) := by
    have h := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl R X Y))
      (IsSemisimpleModule.range (LinearMap.inr R X Y))
    rw [LinearMap.sup_range_inl_inr] at h
    exact h.congr Submodule.topEquiv.symm
  obtain ⟨a, ha⟩ := jacobson_density p E
  refine ⟨a, ?_, ?_⟩
  · intro x hx
    exact congrArg Prod.fst (ha (x, 0) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))).symm
  · intro y hy
    exact congrArg Prod.snd (ha (0, y) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))).symm

end ClassicalFPP
