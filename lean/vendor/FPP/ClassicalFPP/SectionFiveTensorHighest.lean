import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.Contraction
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.HighestWeightVector

/-! Highest-weight tensors from maps on the contragredient representation. -/

noncomputable section
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable {g M E : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup E] [Module ℂ E]

def tensorDualHomLinearEquiv (M E : Type*) [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup E] [Module ℂ E] :
    M ⊗[ℂ] E ≃ₗ[ℂ] (Module.Dual ℂ M →ₗ[ℂ] E) :=
  (TensorProduct.congr (Module.evalEquiv ℂ M) (LinearEquiv.refl ℂ E)).trans
    (dualTensorHomEquiv ℂ (Module.Dual ℂ M) E)

@[simp] theorem tensorDualHomLinearEquiv_tmul (m : M) (v : E) (φ : Module.Dual ℂ M) :
    tensorDualHomLinearEquiv M E (m ⊗ₜ[ℂ] v) φ = φ m • v := rfl

variable [LieRingModule g M] [LieModule ℂ g M] [LieRingModule g E] [LieModule ℂ g E]

def tensorDualHomLieEquiv : M ⊗[ℂ] E ≃ₗ⁅ℂ,g⁆ (Module.Dual ℂ M →ₗ[ℂ] E) :=
  { tensorDualHomLinearEquiv M E with
    map_lie' := by
      intro x t
      ext φ
      change tensorDualHomLinearEquiv M E ⁅x, t⁆ φ =
        ⁅x, tensorDualHomLinearEquiv M E t⁆ φ
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        simp only [lie_add, map_add, LinearMap.add_apply, ha, hb]
      | tmul m v =>
        simp [TensorProduct.LieModule.lie_tmul_right, LieHom.lie_apply, lie_smul,
          Module.Dual.lie_apply, add_comm] }

/-- The contragredient tensor correspondence turns positive-root covariance
and the Cartan weight relation into an actual highest-weight tensor. -/
theorem exists_tensor_highestWeight_of_dual_map
    (h n : LieSubalgebra ℂ g) (χ : Module.Dual ℂ h)
    (f : Module.Dual ℂ M →ₗ[ℂ] E) (hf : f ≠ 0)
    (hn : ∀ X ∈ n, ∀ φ, ⁅X, f φ⁆ = f ⁅X, φ⁆)
    (hχ : ∀ H : h, ∀ φ, ⁅(H : g), f φ⁆ - f ⁅(H : g), φ⁆ = χ H • f φ) :
    ∃ t : M ⊗[ℂ] E, Langlands.RealCoveringGroups.IsHighestWeightVector h n χ t := by
  let e := tensorDualHomLieEquiv (g := g) (M := M) (E := E)
  let t := e.symm f
  have ht : e t = f := e.apply_symm_apply f
  refine ⟨t, ?_, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro hz
    apply hf
    rw [← ht, hz, map_zero]
  · intro H
    change ⁅(H : g), t⁆ = χ H • t
    apply e.injective
    have he : e ⁅(H : g), t⁆ = ⁅(H : g), e t⁆ := e.toLieModuleHom.map_lie _ _
    rw [he, map_smul, ht]
    ext φ
    exact hχ H φ
  · intro X hX
    apply e.injective
    have he : e ⁅X, t⁆ = ⁅X, e t⁆ := e.toLieModuleHom.map_lie _ _
    rw [he, ht, map_zero]
    ext φ
    simp only [LieHom.lie_apply, hn X hX φ, sub_self, LinearMap.zero_apply]

omit [FiniteDimensional ℂ M] in
/-- A homomorphism on a cyclic Lie module is determined by the image of its generator. -/
theorem covariant_map_zero_of_cyclic (n : LieSubalgebra ℂ g) (v : M)
    (hgen : LieSubmodule.lieSpan ℂ n {v} = ⊤) (f : M →ₗ[ℂ] E) (hv : f v = 0)
    (hf : ∀ X ∈ n, ⁅X, f⁆ = 0) : f = 0 := by
  let K : LieSubmodule ℂ n M :=
    { f.ker with
      lie_mem := by
        intro X m hm
        change f ⁅(X : g), m⁆ = 0
        have he := congrArg (fun F : M →ₗ[ℂ] E ↦ F m) (hf X X.property)
        change ⁅(X : g), f m⁆ - f ⁅(X : g), m⁆ = 0 at he
        rw [show f m = 0 from hm, lie_zero, zero_sub, neg_eq_zero] at he
        exact he }
  have hle : LieSubmodule.lieSpan ℂ n {v} ≤ K :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hv)
  rw [hgen] at hle
  ext m
  exact hle (by trivial)

/-- For a cyclic lowest dual vector, the Cartan relation need only be
checked on that vector. Positive-root covariance propagates it. -/
theorem exists_tensor_highestWeight_of_cyclic_dual_map
    (h n : LieSubalgebra ℂ g) (κ ν : Module.Dual ℂ h) (φ₀ : Module.Dual ℂ M)
    (hgen : LieSubmodule.lieSpan ℂ n {φ₀} = ⊤)
    (hnorm : ∀ H : h, ∀ X ∈ n, ⁅(H : g), X⁆ ∈ n)
    (f : Module.Dual ℂ M →ₗ[ℂ] E) (hv : f φ₀ ≠ 0)
    (hn : ∀ X ∈ n, ∀ φ, ⁅X, f φ⁆ = f ⁅X, φ⁆)
    (hκ : ∀ H : h, ⁅(H : g), φ₀⁆ = κ H • φ₀)
    (hν : ∀ H : h, ⁅(H : g), f φ₀⁆ = ν H • f φ₀) :
    ∃ t : M ⊗[ℂ] E, Langlands.RealCoveringGroups.IsHighestWeightVector h n (ν - κ) t := by
  have hf : f ≠ 0 := fun hz ↦ hv (by rw [hz]; rfl)
  have hfN (X : g) (hX : X ∈ n) : ⁅X, f⁆ = 0 := by
    ext φ
    simp only [LieHom.lie_apply, hn X hX φ, sub_self, LinearMap.zero_apply]
  apply exists_tensor_highestWeight_of_dual_map h n (ν - κ) f hf hn
  intro H φ
  let q : Module.Dual ℂ M →ₗ[ℂ] E := ⁅(H : g), f⁆ - (ν - κ) H • f
  have hq : ∀ X ∈ n, ⁅X, q⁆ = 0 := by
    intro X hX
    have hb : ⁅X, (H : g)⁆ ∈ n := by
      rw [← lie_skew]
      exact n.neg_mem (hnorm H X hX)
    change ⁅X, ⁅(H : g), f⁆ - (ν - κ) H • f⁆ = 0
    rw [lie_sub, lie_smul, leibniz_lie, hfN X hX, hfN _ hb]
    simp
  have hq₀ : q φ₀ = 0 := by
    simp only [q, LinearMap.sub_apply, LinearMap.smul_apply, LieHom.lie_apply,
      hκ, map_smul, hν, sub_smul, sub_self]
  have hz : q = 0 := covariant_map_zero_of_cyclic n φ₀ hgen q hq₀ hq
  have he := congrArg (fun F : Module.Dual ℂ M →ₗ[ℂ] E ↦ F φ) hz
  change (⁅(H : g), f φ⁆ - f ⁅(H : g), φ⁆) - (ν - κ) H • f φ = 0 at he
  exact sub_eq_zero.mp he

end ClassicalFPP.SectionFive
