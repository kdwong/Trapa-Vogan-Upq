import ClassicalFPP.SimpleTensorEvaluation
import ClassicalFPP.FiniteIsotypicSchur

/-! # Tensor evaluation for a simple factor with a finite invariant space -/

noncomputable section
open ClassicalFPP Submodule
open scoped TensorProduct
namespace Upq.FactorEvaluation
variable {V W Y : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y]

private def pairs (T : V →ₗ[ℂ] W →ₗ[ℂ] Y) :
    Subalgebra ℂ (Module.End ℂ V × Module.End ℂ Y) where
  carrier := {g | ∀ x w, T (g.1 x) w = g.2 (T x w)}
  algebraMap_mem' c := by
    intro x w
    change T (c • x) w = c • T x w
    rw [map_smul,LinearMap.smul_apply]
  add_mem' := by
    intro a b ha hb x w
    change T (a.1 x + b.1 x) w = a.2 (T x w) + b.2 (T x w)
    rw [map_add,LinearMap.add_apply,ha x w,hb x w]
  mul_mem' := by
    intro a b ha hb x w
    change T (a.1 (b.1 x)) w = a.2 (b.2 (T x w))
    rw [ha _ _,hb _ _]

/-- FPP's tensor evaluation lemma applied to the algebra of pairs
of endomorphisms commuting with the given family of maps. -/
theorem injective [Nontrivial V] {ι : Type} (E : ι → Module.End ℂ V) (U : ι → Module.End ℂ Y)
    (hs : ∀ S : Submodule ℂ V, (∀ i x, x ∈ S → E i x ∈ S) → S ≠ ⊥ → S = ⊤)
    (B : Submodule ℂ V) [FiniteDimensional ℂ B] (hb : B ≠ ⊥)
    (hc : ∀ f : Module.End ℂ V, (∀ i x, f (E i x) = E i (f x)) → ∀ x ∈ B, f x ∈ B)
    (T : V →ₗ[ℂ] W →ₗ[ℂ] Y) (ht : ∀ i x w, T (E i x) w = U i (T x w))
    (hne : ∀ w, (∀ x, T x w = 0) → w = 0) :
    Function.Injective (TensorProduct.lift T) := by
  let A := pairs T
  let mV : Module A V := Module.compHom V ((AlgHom.fst ℂ _ _).comp A.val).toRingHom
  let mY : Module A Y := Module.compHom Y ((AlgHom.snd ℂ _ _).comp A.val).toRingHom
  let : IsScalarTower ℂ A V := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : IsScalarTower ℂ A Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let a (i) : A := ⟨(E i,U i),ht i⟩
  have : IsSimpleModule A V := by
    apply (isSimpleModule_iff A V).mpr
    apply IsSimpleOrder.of_forall_eq_top
    intro S hS
    have h : S.restrictScalars ℂ = ⊤ := by
      refine hs _ ?_ (by simpa using hS)
      intro i x hx
      exact S.smul_mem (a i) hx
    exact top_unique (fun v _ ↦ show v ∈ S.restrictScalars ℂ by rw [h]; trivial)
  let J : W →ₗ[ℂ] (V →ₗ[A] Y) :=
    { toFun := fun w ↦
        { toFun := fun v ↦ T v w
          map_add' := by intros; simp
          map_smul' := fun a v ↦ a.property v w }
      map_add' w z := LinearMap.ext fun v ↦ map_add (T v) w z
      map_smul' c w := LinearMap.ext fun v ↦ map_smul (T v) c w }
  have hJ : Function.Injective J :=
    (injective_iff_map_eq_zero _).mpr (fun w hw ↦ hne w fun v ↦ LinearMap.congr_fun hw v)
  have he : TensorProduct.lift T = moduleTensorEvaluation.comp (J.lTensor V) := by ext; rfl
  rw [he]
  refine (moduleTensorEvaluation_injective (A := A) (V := V) (X := Y) ?_).comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := V) J hJ)
  exact endomorphism_scalar_of_finite_stable_subspace B hb
    (fun f ↦ hc (f.restrictScalars ℂ) (fun i x ↦ f.map_smul (a i) x))

end Upq.FactorEvaluation
end
