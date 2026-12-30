import ClassicalFPP.SectionFourParabolicMatrixRootCoroot

/-! The actual derived Weyl action permutes the normalized matrix coroots. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan

section RootPairing
variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Permutation of normalized coordinate differences determines the contravariant coroot action. -/
theorem rootPairing_coroot_permutation_of_coordinate_weights
    (P : RootPairing ι ℂ M N) (n : ℕ) (φ : Fin n → M)
    (C : ∀ i j : Fin n, i ≠ j → N)
    (hroot : ∀ (i j : Fin n) (hij : i ≠ j),
      ∃ α, P.root α = φ i - φ j ∧ P.coroot α = C i j hij)
    (w : P.Aut) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, RootPairing.Equiv.weightHom P w (φ i) = φ (σ i))
    (i j : Fin n) (hij : i ≠ j) :
    w.toHom.coweightMap (C (σ i) (σ j) (fun he ↦ hij (σ.injective he))) = C i j hij := by
  obtain ⟨α, hα, hcα⟩ := hroot i j hij
  obtain ⟨β, hβ, hcβ⟩ := hroot (σ i) (σ j) (fun he ↦ hij (σ.injective he))
  have hindex : w.indexEquiv α = β := by
    apply P.root.injective
    rw [← RootPairing.Hom.root_weightMap_apply P P α w.toHom]
    change RootPairing.Equiv.weightHom P w (P.root α) = P.root β
    rw [hα, hβ, map_sub, hσ i, hσ j]
  have he := RootPairing.Hom.coroot_coweightMap_apply P P β w.toHom
  have hi : w.indexEquiv.symm β = α := by rw [← hindex, Equiv.symm_apply_apply]
  rwa [hi, hcβ, hcα] at he

end RootPairing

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

local notation "R" => Q.leviDerivedPositiveCartan.rootSystem
local notation "C(" i "," j "," hij ")" => productMatrixDerivedCoroot Q n e r hr i j hij

/-- The contravariant derived Weyl action permutes the actual matrix coroot lifts. -/
theorem productMatrixDerivedWeyl_coroot_permutation
    (w : (R).weylGroup) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (i j : Fin n) (hij : i ≠ j),
      w.val.toHom.coweightMap (C(σ i, σ j, fun he ↦ hij (σ.injective he))) = C(i, j, hij) := by
  obtain ⟨σ, hσ⟩ := productMatrixDerivedWeyl_coordinate_permutation Q n r e hr w
  exact ⟨σ, rootPairing_coroot_permutation_of_coordinate_weights (R) n
    (productMatrixDerivedCoordinateWeight Q n r)
    (productMatrixDerivedCoroot Q n e r hr)
    (exists_productMatrixDerivedRoot_coroot Q n e r hr) w.val σ hσ⟩

/-- A derived Weyl orbit therefore identifies evaluations on the corresponding
actual matrix coroots, in precisely the same unsigned coordinate order. -/
theorem productMatrixDerivedWeyl_coroot_evaluation
    (w : (R).weylGroup) (η : Module.Dual ℂ Q.leviDerivedCartan) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (i j : Fin n) (hij : i ≠ j),
      (w.val.weightEquiv (R) (R) η) (C(σ i, σ j, fun he ↦ hij (σ.injective he))) =
        η (C(i, j, hij)) := by
  obtain ⟨σ, hσ⟩ := productMatrixDerivedWeyl_coroot_permutation Q n e r hr w
  refine ⟨σ, fun i j hij ↦ ?_⟩
  have he := RootPairing.Hom.weight_coweight_transpose_apply (R) (R)
    (C(σ i, σ j, fun he ↦ hij (σ.injective he))) w.val.toHom
  have he' := LinearMap.congr_fun he η
  change (w.val.weightEquiv (R) (R) η) (C(σ i, σ j, fun he ↦ hij (σ.injective he))) =
    η (w.val.toHom.coweightMap (C(σ i, σ j, fun he ↦ hij (σ.injective he)))) at he'
  rwa [hσ i j hij] at he'

end ClassicalFPP.SectionFour
