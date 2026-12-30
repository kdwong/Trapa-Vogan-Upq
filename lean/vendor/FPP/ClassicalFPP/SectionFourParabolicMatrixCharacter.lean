import ClassicalFPP.SectionFourParabolicMatrixParameterSeparation
import ClassicalFPP.SectionFourMatrixInfinitesimalProjection

/-! Exact Cartan evaluation and central-character restriction to a defining matrix factor. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {S : Type*} [LieRing S] [LieAlgebra ℂ S] (n : ℕ)
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "I" => productMatrixCartanInclusion Q n e r hr

/-- Evaluation on the actual matrix Cartan section is ordinary evaluation
at its exact defining parameter row, including its central coordinate. -/
theorem productMatrixCartanEvaluation_comp (ψ : Module.Dual ℂ Q.C.h) :
    (cartanEnvelopingEvaluation ψ).comp (Umap (I)) =
      matrixCartanEvaluation n (productMatrixParameterRow Q n e r hr ψ) := by
  have he : ψ.comp (I).toLinearMap =
      matrixRowWeight n (productMatrixParameterRow Q n e r hr ψ) := by
    apply LinearMap.ext
    intro H
    change ψ ((I) H) = matrixRowWeight n (productMatrixParameterRow Q n e r hr ψ) H
    rw [matrixDiagonalUnit_span n H]
    simp only [map_sum, map_smul, matrixRowWeight_diagonalUnit]
    rfl
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro H
  change cartanEnvelopingEvaluation ψ (Umap (I) (ι ℂ H)) =
    matrixCartanEvaluation n (productMatrixParameterRow Q n e r hr ψ) (ι ℂ H)
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, cartanEnvelopingEvaluation_ι]
  rw [matrixCartanEvaluation, lift_ι_apply]
  change ψ ((I) H) = matrixRowWeight n (productMatrixParameterRow Q n e r hr ψ) H
  exact LinearMap.congr_fun he H

omit r hr in
/-- Restriction to an actual direct factor retains the exact full enveloping
central character through its constructed center inclusion. -/
theorem parabolicProductFirst_hasInfinitesimalCharacter
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter σ χ) :
    HasInfinitesimalCharacter
      (σ.comp (e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin n) (Fin n) ℂ) S)))
      (χ.comp (parabolicProductFirstCenter Q e)) := by
  let f := e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin n) (Fin n) ℂ) S)
  have hl : lift ℂ (σ.comp f) = (lift ℂ σ).comp (Umap f) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, lift_ι_apply]
  intro z v
  have he := hχ (parabolicProductFirstCenter Q e z) v
  have hcoe : (parabolicProductFirstCenter Q e z).val = Umap f z.val := by
    change Umap e.toLieHom (productFirstFactorCenter (Matrix (Fin n) (Fin n) ℂ) S z).val = _
    rw [productFirstFactorCenter_coe]
    change ((Umap e.toLieHom).comp (Umap (LieHom.inl ℂ (Matrix (Fin n) (Fin n) ℂ) S))) z.val = _
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp]
  rw [hcoe] at he
  change lift ℂ (σ.comp f) z.val v = χ (parabolicProductFirstCenter Q e z) • v
  rw [hl, AlgHom.comp_apply]
  exact he

end ClassicalFPP.SectionFour
