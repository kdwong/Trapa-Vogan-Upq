import ClassicalFPP.SectionFourOriginalShiftedDominance

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "𝔱c" => originalNativeCompactCartan n
local notation "W" => Module.Dual ℂ 𝔱c
local notation "D" => originalNativeCompactWeightData n

theorem originalNativeCompactCartanBasis_original_element (i : Fin n) :
    (((originalNativeCompactCartanBasis n i).val : (P).k) : g) =
      originalNativeParameterElement n (Pi.single i 1) := by
  have he : originalNativeCompactCartanBasis n i =
      originalNativeCompactCartanParameter n (Pi.single i 1) := by
    apply (originalNativeCompactCartanCoordinates n).injective
    rw [originalNativeCompactCartanCoordinates_parameter]
    simp only [originalNativeCompactCartanBasis, Module.Basis.map_apply,
      LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
    ext k
    by_cases hki : k = i <;> simp [Pi.single_apply, hki]
  exact congrArg (fun T : 𝔱c ↦ ((T.val : (P).k) : g)) he

/-- Imaginary original real compact elements have real native Cartan
coordinates, including the singular elements. -/
theorem originalNativeCompactCartanCoordinates_imaginary_real (T : 𝔱c)
    (Y : (P).kReal) (hT : ((T.val : (P).k) : g) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (i : Fin n) :
    (originalNativeCompactCartanCoordinates n T i).im = 0 := by
  classical
  let b := originalNativeCompactCartanBasis n
  let j : 𝔱c →ₗ[ℂ] g := ((P).k.incl.toLinearMap).comp (𝔱c).incl.toLinearMap
  let γ := complexificationConjugation g₀
  let U : 𝔱c := ∑ k : Fin n, conj (b.repr T k) • b k
  have hjT : j T = ∑ k : Fin n, b.repr T k • j (b k) := by
    have he := congrArg j (b.sum_repr T)
    simpa only [map_sum, map_smul] using he.symm
  have hjU : j U = ∑ k : Fin n, conj (b.repr T k) • j (b k) := by
    simp only [U, map_sum, map_smul]
  have hb (k : Fin n) : γ (j (b k)) = -j (b k) := by
    change complexificationConjugation g₀
      (((originalNativeCompactCartanBasis n k).val : (P).k) : g) =
      -(((originalNativeCompactCartanBasis n k).val : (P).k) : g)
    rw [originalNativeCompactCartanBasis_original_element,
      originalNativeParameterElement_conjugation]
  have hc : γ (j T) = -j U := by
    rw [hjT, map_sum, hjU, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change complexificationConjugation g₀ (b.repr T k • j (b k)) = _
    rw [complexificationConjugation_smul]
    change conj (b.repr T k) • γ (j (b k)) = _
    rw [hb, smul_neg]
  have ht : γ (j T) = -j T := by
    change complexificationConjugation g₀ ((T.val : (P).k) : g) =
      -((T.val : (P).k) : g)
    rw [hT, complexificationConjugation_tmul, Complex.conj_I, TensorProduct.neg_tmul]
  have hu : U = T := by
    apply Subtype.ext
    apply Subtype.ext
    exact neg_injective (hc.symm.trans ht)
  have hr : b.repr U i = conj (b.repr T i) := by
    simp [U, map_sum, map_smul, Finsupp.single_apply]
  have hz : conj (b.repr T i) = b.repr T i :=
    hr.symm.trans (congrArg (fun S : 𝔱c ↦ b.repr S i) hu)
  have hi := congrArg Complex.im hz
  simp only [Complex.conj_im] at hi
  rw [← originalNativeCompactCartanBasis_repr n T i]
  change (b.repr T i).im = 0
  linarith

/-- A weight with real native coordinates is real on every imaginary
element of the original real compact Cartan. -/
theorem originalNativeCompactWeight_real (v : Fin n → ℝ)
    (T : 𝔱c) (Y : (P).kReal)
    (hT : ((T.val : (P).k) : g) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) :
    (originalNativeCompactWeight n (fun i ↦ (v i : ℂ)) T).im = 0 := by
  rw [originalNativeCompactWeight_eval_coordinates, originalNativeCompactWeight_coordinates,
    Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi := originalNativeCompactCartanCoordinates_imaginary_real n T Y hT i
  simp [Complex.mul_im, hi]

theorem originalNativeCompact_shifted_weight_real (μ : Fin n → ℤ)
    (T : 𝔱c) (Y : (P).kReal)
    (hT : ((T.val : (P).k) : g) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) :
    ((originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) +
      (2 : ℕ) • originalNativeCompactRho n) T).im = 0 := by
  rw [originalNativeCompact_shifted_weight_eq]
  have hv : (fun i ↦ (site μ i : ℂ)) =
      (fun i ↦ ((site μ i : ℝ) : ℂ)) := by ext i; simp
  rw [hv]
  exact originalNativeCompactWeight_real n (fun i ↦ (site μ i : ℝ)) T Y hT

end ClassicalFPP.SectionFour
