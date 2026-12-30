import ClassicalFPP.LowestWeightVermaKernel
import ClassicalFPP.EnvelopingChainResolution

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] (C : PositiveCartan g)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "p" => positiveRootSubalgebra C.h C.positiveElement
local notation "n" => C.negativeNilradical

/-- The linear Cartan projection obtained by augmenting both root factors in
the ordered Poincaré–Birkhoff–Witt decomposition. -/
def cartanPBWRetraction : U g →ₗ[ℂ] U C.h :=
  (TensorProduct.lid ℂ (U C.h)).toLinearMap.comp
    ((TensorProduct.map (LieCochain.envelopingAugmentation (g := p)).toLinearMap
      LinearMap.id).comp C.lowestWeightCartanCoordinates)

private theorem cartanPBWRetraction_tmul (a : U p) (v : U C.h) (w : U n) :
    C.cartanPBWRetraction (C.lowestWeightPBWEquiv (a ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w))) =
      C.negativeAugmentation w • (LieCochain.envelopingAugmentation a • v) := by
  simp only [cartanPBWRetraction, LinearMap.comp_apply, C.lowestWeightCartanCoordinates_tmul,
    map_smul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]

@[simp] theorem cartanPBWRetraction_include (v : U C.h) :
    C.cartanPBWRetraction (Umap C.h.incl v) = v := by
  have h := C.cartanPBWRetraction_tmul 1 v 1
  simpa only [C.lowestWeightPBWEquiv_tmul, map_one, one_mul, mul_one, one_smul] using h

theorem cartanPBWRetraction_positive_mul (x : p) (u : U g) :
    C.cartanPBWRetraction (ι ℂ (x : g) * u) = 0 := by
  obtain ⟨t, rfl⟩ := C.lowestWeightPBWEquiv.surjective u
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy, add_zero]
  | tmul a t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy, add_zero]
    | tmul v w =>
      have h : ι ℂ (x : g) * C.lowestWeightPBWEquiv (a ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
          C.lowestWeightPBWEquiv ((ι ℂ x * a) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) := by
        simp only [C.lowestWeightPBWEquiv_tmul, map_mul,
          TauCeti.UniversalEnvelopingAlgebra.map_ι, mul_assoc]
        rfl
      rw [h, C.cartanPBWRetraction_tmul, map_mul, LieCochain.envelopingAugmentation_ι,
        zero_mul, zero_smul, smul_zero]

/-- The Cartan representative of a central element modulo the positive
root right ideal is uniquely its opposite Harish–Chandra projection. -/
theorem oppositeProjection_eq_of_positive_congruence (z : C.Center) (v : U C.h)
    (hv : (z : U g) - Umap C.h.incl v ∈
      Submodule.span ℂ {u : U g | ∃ (x : p) (a : U g), u = ι ℂ (x : g) * a}) :
    C.oppositeProjection z = v := by
  have hk : Submodule.span ℂ {u : U g | ∃ (x : p) (a : U g), u = ι ℂ (x : g) * a} ≤
      C.cartanPBWRetraction.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, a, rfl⟩
    exact LinearMap.mem_ker.mpr (C.cartanPBWRetraction_positive_mul x a)
  have hvalue (u : U C.h) (hu : (z : U g) - Umap C.h.incl u ∈
      Submodule.span ℂ {v : U g | ∃ (x : p) (a : U g), v = ι ℂ (x : g) * a}) :
      C.cartanPBWRetraction z.val = u := by
    have hz := LinearMap.mem_ker.mp (hk hu)
    rwa [map_sub, C.cartanPBWRetraction_include, sub_eq_zero] at hz
  have hp := (existsUnique_opposite_harishChandra_projection_positive
    C.h C.positiveElement C.regular).exists.choose_spec z
  exact (hvalue _ hp).symm.trans (hvalue _ hv)

end ClassicalFPP.PositiveCartan
