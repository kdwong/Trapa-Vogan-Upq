import ClassicalFPP.SectionFourOriginalCompactCoroots
import ClassicalFPP.HermitianInertia
import ClassicalFPP.CartanNoncompactCoaction
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexCartanRootSpaces

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem coordinate_reflection_swap {I : Type*} [DecidableEq I]
    (v : I → ℂ) (i j : I) (hij : i ≠ j) :
    v - (v i - v j) • ((Pi.single i 1 : I → ℂ) - Pi.single j 1) =
      v ∘ Equiv.swap i j := by
  ext k
  by_cases hki : k = i
  · subst k
    simp [Function.comp_def, Equiv.swap_apply_def, Pi.single_apply, hij, Ne.symm hij] <;> ring
  · by_cases hkj : k = j
    · subst k
      simp [Function.comp_def, Equiv.swap_apply_def, Pi.single_apply, hij, Ne.symm hij] <;> ring
    · simp [Function.comp_def, Equiv.swap_apply_of_ne_of_ne hki hkj,
        Pi.single_apply, hki, hkj, Ne.symm hki, Ne.symm hkj]

private theorem euclidean_coordinates_permute {I : Type*} [Fintype I]
    (v w : I → ℂ) (e : I ≃ I) :
    (star (v ∘ e) ⬝ᵥ (w ∘ e)).re = (star v ⬝ᵥ w).re :=
  congrArg Complex.re (Equiv.sum_comp e (fun i ↦ conj (v i) * w i))

variable (r : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair r
local notation "h" => originalNativeCompactCartan r
local notation "D" => originalNativeCompactLieEquiv r
local notation "W" => Module.Dual ℂ h

def originalNativeCompactCartanBasis : Module.Basis (Fin r) ℂ h :=
  (Pi.basisFun ℂ (Fin r)).map (originalNativeCompactCartanCoordinates r).symm

theorem originalNativeCompactCartanBasis_matrix (i : Fin r) :
    D (originalNativeCompactCartanBasis r i).val =
      Matrix.diagonal (Pi.single i 1) := by
  change D ((D).symm (Matrix.diagonal ((Pi.basisFun ℂ (Fin r)) i))) = _
  rw [(D).apply_symm_apply]
  congr 1
  ext j
  simp

/-- The coordinates of a weight on the original diagonal compact Cartan. -/
def originalNativeCompactWeightCoordinates : W →ₗ[ℂ] (Fin r → ℂ) where
  toFun μ i := μ (originalNativeCompactCartanBasis r i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem originalNativeCompactWeightCoordinates_injective :
    Function.Injective (originalNativeCompactWeightCoordinates r) := by
  intro μ ν he
  apply (originalNativeCompactCartanBasis r).ext
  intro i
  exact congrFun he i

theorem originalNativeCompactWeightCoordinates_root (α : (h).root) :
    originalNativeCompactWeightCoordinates r α.1.toLinear =
      Pi.single (originalNativeCompactRootPair r α).val.1 1 -
        Pi.single (originalNativeCompactRootPair r α).val.2 1 := by
  ext i
  change α.1 (originalNativeCompactCartanBasis r i) = _
  rw [(originalNativeCompactRootPair r α).property.2, originalNativeCompactCartanBasis_matrix]
  simp [Pi.single_apply, eq_comm]

theorem originalNativeCompactCoroot_basis (α : (h).root) :
    originalNativeCompactCoroot r α =
      originalNativeCompactCartanBasis r (originalNativeCompactRootPair r α).val.1 -
        originalNativeCompactCartanBasis r (originalNativeCompactRootPair r α).val.2 := by
  apply (originalNativeCompactCartanCoordinates r).injective
  change (originalNativeCompactCartanCoordinates r)
      ((originalNativeCompactCartanCoordinates r).symm _) = _
  rw [(originalNativeCompactCartanCoordinates r).apply_symm_apply, map_sub]
  simp [originalNativeCompactCartanBasis]

theorem originalNativeCompactWeightCoordinates_reflection (α : (h).root) (μ : W) :
    originalNativeCompactWeightCoordinates r
        (μ - μ (originalNativeCompactCoroot r α) • α.1.toLinear) =
      (originalNativeCompactWeightCoordinates r μ) ∘
        Equiv.swap (originalNativeCompactRootPair r α).val.1
          (originalNativeCompactRootPair r α).val.2 := by
  let i := (originalNativeCompactRootPair r α).val.1
  let j := (originalNativeCompactRootPair r α).val.2
  have hij : i ≠ j := (originalNativeCompactRootPair r α).property.1
  have hc : μ (originalNativeCompactCoroot r α) =
      originalNativeCompactWeightCoordinates r μ i -
        originalNativeCompactWeightCoordinates r μ j := by
    rw [originalNativeCompactCoroot_basis, map_sub]
    rfl
  have hr := originalNativeCompactWeightCoordinates_root r α
  let L : W →ₗ[ℂ] (Fin r → ℂ) := originalNativeCompactWeightCoordinates r
  have hm : L (μ - μ (originalNativeCompactCoroot r α) • α.1.toLinear) =
      L μ - μ (originalNativeCompactCoroot r α) • L α.1.toLinear :=
    (map_sub L _ _).trans
      (congrArg (fun v : Fin r → ℂ ↦ L μ - v) (map_smul L _ _))
  have he := congrArg₂
    (fun (z : ℂ) (v : Fin r → ℂ) ↦ L μ - z • v) hc hr
  exact hm.trans (he.trans (coordinate_reflection_swap (L μ) i j hij))

/-- The Euclidean form on complex weights, regarded as a real form. -/
def originalNativeCompactWeightForm : LinearMap.BilinForm ℝ W :=
  hermitianRealPart (((matrixSesquilinear (1 : Matrix (Fin r) (Fin r) ℂ)).compl₂
    (originalNativeCompactWeightCoordinates r)).comp (originalNativeCompactWeightCoordinates r))

theorem originalNativeCompactWeightForm_apply (μ ν : W) :
    originalNativeCompactWeightForm r μ ν =
      (star (originalNativeCompactWeightCoordinates r μ) ⬝ᵥ
        originalNativeCompactWeightCoordinates r ν).re := by
  change (matrixSesquilinear (1 : Matrix (Fin r) (Fin r) ℂ)
    (originalNativeCompactWeightCoordinates r μ) (originalNativeCompactWeightCoordinates r ν)).re = _
  rw [matrixSesquilinear_apply, Matrix.one_mulVec]

theorem originalNativeCompactWeightForm_symmetric :
    (originalNativeCompactWeightForm r).IsSymm := by
  refine ⟨?_⟩
  intro μ ν
  rw [originalNativeCompactWeightForm_apply, originalNativeCompactWeightForm_apply]
  simp only [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem originalNativeCompactWeightForm_positive (μ : W) (hμ : μ ≠ 0) :
    0 < originalNativeCompactWeightForm r μ μ := by
  have hcoord : originalNativeCompactWeightCoordinates r μ ≠ 0 := by
    intro he
    exact hμ (originalNativeCompactWeightCoordinates_injective r
      (he.trans (map_zero (originalNativeCompactWeightCoordinates r)).symm))
  obtain ⟨i, hi⟩ : ∃ i, originalNativeCompactWeightCoordinates r μ i ≠ 0 := by
    by_contra! he
    exact hcoord (funext he)
  rw [originalNativeCompactWeightForm_apply]
  have ht (z : ℂ) : (conj z * z).re = Complex.normSq z := by
    simp [Complex.mul_re, Complex.normSq_apply] <;> ring
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, ht]
  exact Finset.sum_pos' (fun k _ ↦ Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

theorem originalNativeCompactWeightForm_reflection (α : (h).root) (μ ν : W) :
    originalNativeCompactWeightForm r
        (μ - μ (originalNativeCompactCoroot r α) • α.1.toLinear)
        (ν - ν (originalNativeCompactCoroot r α) • α.1.toLinear) =
      originalNativeCompactWeightForm r μ ν := by
  have hm := originalNativeCompactWeightCoordinates_reflection r α μ
  have hn := originalNativeCompactWeightCoordinates_reflection r α ν
  have he := congrArg₂ (fun (v w : Fin r → ℂ) ↦ (star v ⬝ᵥ w).re) hm hn
  exact (originalNativeCompactWeightForm_apply r _ _).trans
    (he.trans ((euclidean_coordinates_permute
      (originalNativeCompactWeightCoordinates r μ) (originalNativeCompactWeightCoordinates r ν)
      (Equiv.swap (originalNativeCompactRootPair r α).val.1 (originalNativeCompactRootPair r α).val.2)).trans
        (originalNativeCompactWeightForm_apply r μ ν).symm))

/-- The complete compact weight data of the original split symplectic
Cartan pair, with the native diagonal Cartan and its original root vectors. -/
def originalNativeCompactWeightData : CompactWeightData (P) where
  «h» := originalNativeCompactCartan r
  positiveElement := originalNativeCompactPositiveElement r
  regular := originalNativeCompactPositiveElement_regular r
  coroot := originalNativeCompactCoroot r
  coroot_normalized := originalNativeCompactCoroot_normalized r
  coroot_bracket := originalNativeCompactCoroot_bracket r
  weightForm := originalNativeCompactWeightForm r
  symmetric := originalNativeCompactWeightForm_symmetric r
  positive := originalNativeCompactWeightForm_positive r
  reflection_invariant := originalNativeCompactWeightForm_reflection r
  noncompact := (P).noncompactAdjointSubcomodule (compactCoordinateAlgebraicPointsSeparate r)
  noncompact_carrier := rfl

theorem originalNativeCompactWeightData_exists :
    ∃ data : CompactWeightData (P), data.h = originalNativeCompactCartan r :=
  ⟨originalNativeCompactWeightData r, rfl⟩

end ClassicalFPP.SectionFour
