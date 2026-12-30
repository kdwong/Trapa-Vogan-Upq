import ClassicalFPP.AugmentationCotangent
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.Ring

noncomputable section

open Langlands.AlgebraicGeometry Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

section Euler

variable {B : Type*} [CommRing B] [Algebra ℂ B]

private theorem euler_on_ideal_powers (m : Ideal B) (E : Derivation ℂ B B)
    (hE : ∀ a ∈ m, E a - a ∈ m ^ 2) (n : ℕ) :
    ∀ a ∈ m ^ (n + 1), E a - ((n + 1 : ℕ) : ℂ) • a ∈ m ^ (n + 2) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, Nat.cast_one, one_smul] using hE
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      have h₁ := Ideal.mul_mem_mul hy (ih x hx)
      have h₂ := Ideal.mul_mem_mul hx (hE y hy)
      have h₁' : y * (E x - ((n + 1 : ℕ) : ℂ) • x) ∈ m ^ (n + 3) := by
        simpa only [← pow_succ', Nat.add_assoc] using h₁
      have h₂' : x * (E y - y) ∈ m ^ (n + 3) := by
        simpa only [← pow_add, Nat.add_assoc] using h₂
      convert (m ^ (n + 3)).add_mem h₁' h₂' using 1
      rw [E.leibniz]
      simp only [Algebra.smul_def, map_natCast, smul_eq_mul, Algebra.algebraMap_self_apply]
      push_cast
      ring
    · intro x y hx hy
      simpa only [map_add, smul_add, add_sub_add_comm] using (m ^ (n + 3)).add_mem hx hy

private theorem ideal_le_powers_of_euler (m : Ideal B) (E : Derivation ℂ B B)
    (hE : ∀ a ∈ m, E a - a ∈ m ^ 2) (I : Ideal B) (hI : I ≤ m)
    (hEI : ∀ a ∈ I, E a ∈ m * I) : ∀ n : ℕ, I ≤ m ^ n := by
  intro n
  induction n with
  | zero => simp only [pow_zero, Ideal.one_eq_top]; exact le_top
  | succ n ih =>
    cases n with
    | zero => simpa only [zero_add, pow_one] using hI
    | succ k =>
      intro a ha
      have hd : E a ∈ m ^ (k + 2) := by
        have h := (Ideal.mul_mono le_rfl ih) (hEI a ha)
        simpa only [← pow_succ'] using h
      have hp := euler_on_ideal_powers m E hE k a (ih ha)
      have hn : ((k + 1 : ℕ) : ℂ) • a ∈ m ^ (k + 2) := by
        convert (m ^ (k + 2)).sub_mem hd hp using 1
        abel
      have h := ((m ^ (k + 2)).restrictScalars ℂ).smul_mem
        (((k + 1 : ℕ) : ℂ)⁻¹) hn
      have hn0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      simpa only [smul_smul, inv_mul_cancel₀ hn0, one_smul, Submodule.restrictScalars_mem] using h

end Euler

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝔪" => hopfAugmentationIdeal ℂ B
local notation "C" => Ideal.Cotangent (hopfAugmentationIdeal ℂ B)
local notation "L" => AlgebraicGroupLieAlgebra ℂ B

/-- A finite cotangent basis gives an original algebraic derivation acting
as the identity modulo the square of the augmentation ideal. -/
theorem exists_augmentationEuler [FiniteDimensional ℂ (C)] :
    ∃ E : Derivation ℂ B B,
      (∀ a ∈ 𝔪, E a - a ∈ (𝔪) ^ 2) ∧
      ∀ I : Ideal B, (∀ (D : L) a, a ∈ I → D.val a ∈ I) →
        ∀ a ∈ I, E a ∈ (𝔪) * I := by
  classical
  let b := Module.finBasis ℂ (C)
  choose x hx using fun i ↦ (𝔪).toCotangent_surjective (b i)
  let d (i : Fin (Module.finrank ℂ (C))) : L := tangentCotangentEquiv.symm (b.coord i)
  let E : Derivation ℂ B B := ∑ i, (x i : B) • (d i).val
  have hEval (a : B) : E a = ∑ i, (x i : B) * (d i).val a := by
    change Derivation.coeFnAddMonoidHom (∑ i, (x i : B) • (d i).val) a = _
    rw [map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
  have hEI (I : Ideal B) (hI : ∀ (D : L) a, a ∈ I → D.val a ∈ I) (a : B) (ha : a ∈ I) :
      E a ∈ (𝔪) * I := by
    rw [hEval]
    exact ((𝔪) * I).sum_mem fun i _ ↦ Ideal.mul_mem_mul (x i).property (hI (d i) a ha)
  refine ⟨E, ?_, hEI⟩
  intro a ha
  have hEm : E a ∈ 𝔪 := by
    have h := hEI ⊤ (fun _ _ _ ↦ Submodule.mem_top) a Submodule.mem_top
    simpa only [Ideal.mul_top] using h
  apply (mem_augmentation_sq_iff (E a - a) ((𝔪).sub_mem hEm ha)).mpr
  intro D
  have ht (i) : tangentFunctional B D (x i) = tangentCotangentEquiv D (b i) := by
    rw [← tangentCotangentEquiv_augmentationClass, hopfAugmentationClass_of_mem, hx]
  have hv (i) : tangentFunctional B (d i) a = b.coord i (hopfAugmentationClass ℂ B a) := by
    rw [← tangentCotangentEquiv_augmentationClass]
    exact LinearMap.congr_fun (tangentCotangentEquiv.apply_symm_apply (b.coord i)) _
  have hs := congrArg (tangentCotangentEquiv D) (b.sum_repr (hopfAugmentationClass ℂ B a))
  have hsum : ∑ i, tangentFunctional B D (x i) * tangentFunctional B (d i) a =
      tangentFunctional B D a := by
    simp_rw [ht, hv]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, Module.Basis.coord_apply,
      tangentCotangentEquiv_augmentationClass] using hs
  rw [map_sub, hEval, map_sum]
  simp_rw [tangentFunctional_mul]
  simp only [show ∀ i, Coalgebra.counit (R := ℂ) (x i : B) = 0 from fun i ↦ (x i).property,
    zero_mul, add_zero]
  exact sub_eq_zero.mpr hsum

/-- An ideal stable under the original invariant derivations and vanishing
at the identity is contained in every power of the original augmentation ideal. -/
theorem invariantDerivationStableIdeal_le_powers [FiniteDimensional ℂ (C)]
    (I : Ideal B) (hI : I ≤ 𝔪) (hstable : ∀ (D : L) a, a ∈ I → D.val a ∈ I) (n : ℕ) :
    I ≤ (𝔪) ^ n := by
  obtain ⟨E, hE, hEI⟩ := exists_augmentationEuler (B := B)
  exact ideal_le_powers_of_euler (𝔪) E hE I hI (hEI I hstable) n

/-- For a Noetherian domain, the existing Krull intersection theorem completes
the algebraic ideal-separation argument. -/
theorem invariantDerivationStableIdeal_eq_bot_of_noetherian_domain
    [FiniteDimensional ℂ (C)] [IsNoetherianRing B] [IsDomain B]
    (I : Ideal B) (hI : I ≤ 𝔪) (hstable : ∀ (D : L) a, a ∈ I → D.val a ∈ I) : I = ⊥ := by
  have hm : (𝔪) ≠ ⊤ := by
    intro h
    have hx : (1 : B) ∈ 𝔪 := by rw [h]; exact Submodule.mem_top
    have hz : (1 : ℂ) = 0 := by
      simpa only [hopfAugmentationIdeal, RingHom.mem_ker, map_one] using hx
    exact one_ne_zero hz
  apply bot_unique
  rw [← (𝔪).iInf_pow_eq_bot_of_isDomain hm]
  exact le_iInf fun n ↦ invariantDerivationStableIdeal_le_powers I hI hstable n

namespace CartanPair

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (T : Representations.{u} (P.compactLiePair hC))

/-- The ORIGINAL compact-type coefficient ideal of a Lie-stable subspace
lies in every augmentation power, with no extra hypothesis on the coordinate algebra. -/
theorem compactType_lieStable_coefficientIdeal_le_powers
    (S : Submodule ℂ T.V) (hS : ∀ (X : P.k) v, v ∈ S → T.action X v ∈ S) (n : ℕ) :
    letI := T.coaction
    subspaceCoefficientIdeal (B := ℂ ⊗[ℝ] A₀) S ≤
      (hopfAugmentationIdeal ℂ (ℂ ⊗[ℝ] A₀)) ^ n := by
  letI := T.coaction
  letI := P.finiteDimensional_compactAugmentationCotangent
  apply invariantDerivationStableIdeal_le_powers _ (subspaceCoefficientIdeal_le_augmentation S) ?_ n
  intro D a ha
  apply subspaceCoefficientIdeal_derivation_mem S ?_ D ha
  intro E v hv
  exact (LinearMap.congr_fun (T.differential E) v) ▸
    hS ((P.compactLiePair hC).inclusion E) v hv

end CartanPair
end ClassicalFPP
