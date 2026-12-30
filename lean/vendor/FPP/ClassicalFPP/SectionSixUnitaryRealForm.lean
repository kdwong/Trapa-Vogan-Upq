import ClassicalFPP.SectionSixUnitaryCentralizer
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexCartanRootSpaces

/-! The real conjugation and real and imaginary parts of an indefinite unitary algebra. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

def unitarySignatureConjugation (D : Matrix J J ℝ) :
    Matrix J J ℂ →ₗ⋆[ℂ] Matrix J J ℂ where
  toFun X := -D.map (algebraMap ℝ ℂ) * star X * D.map (algebraMap ℝ ℂ)
  map_add' X Y := by simp only [star_add, mul_add, add_mul]
  map_smul' c X := by simp only [star_smul, mul_smul_comm, smul_mul_assoc, starRingEnd_apply]

theorem matrix_involution_conjugation_mul (H X Y : Matrix J J ℂ) (hH : H * H = 1) :
    (H * X * H) * (H * Y * H) = H * (X * Y) * H := by
  calc
    _ = H * (X * (H * H) * Y) * H := by simp only [mul_assoc]
    _ = _ := by rw [hH, mul_one]

theorem unitarySignatureConjugation_involutive (D : Matrix J J ℝ)
    (hDstar : star (D.map (algebraMap ℝ ℂ)) = D.map (algebraMap ℝ ℂ))
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1) :
    Function.Involutive (unitarySignatureConjugation D) := by
  intro X
  change -D.map (algebraMap ℝ ℂ) *
    star (-D.map (algebraMap ℝ ℂ) * star X * D.map (algebraMap ℝ ℂ)) *
      D.map (algebraMap ℝ ℂ) = X
  simp only [star_mul, star_neg, star_star, hDstar, mul_neg, neg_mul, neg_neg]
  calc
    _ = (D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ)) * X *
        (D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ)) := by simp only [mul_assoc]
    _ = X := by rw [hD, one_mul, mul_one]

theorem unitarySignatureConjugation_lie (D : Matrix J J ℝ)
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)
    (X Y : Matrix J J ℂ) :
    unitarySignatureConjugation D ⁅X, Y⁆ =
      ⁅unitarySignatureConjugation D X, unitarySignatureConjugation D Y⁆ := by
  change -D.map (algebraMap ℝ ℂ) * star (X * Y - Y * X) * D.map (algebraMap ℝ ℂ) =
    (-D.map (algebraMap ℝ ℂ) * star X * D.map (algebraMap ℝ ℂ)) *
      (-D.map (algebraMap ℝ ℂ) * star Y * D.map (algebraMap ℝ ℂ)) -
    (-D.map (algebraMap ℝ ℂ) * star Y * D.map (algebraMap ℝ ℂ)) *
      (-D.map (algebraMap ℝ ℂ) * star X * D.map (algebraMap ℝ ℂ))
  simp only [star_sub, star_mul, neg_mul, mul_neg, neg_neg]
  rw [matrix_involution_conjugation_mul _ _ _ hD,
    matrix_involution_conjugation_mul _ _ _ hD]
  noncomm_ring

theorem unitarySignatureConjugation_fixed_iff (D : Matrix J J ℝ)
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)
    (X : Matrix J J ℂ) :
    unitarySignatureConjugation D X = X ↔ X ∈ unitarySignatureLie D := by
  rw [mem_unitarySignatureLie_iff]
  constructor
  · intro h
    have he : -D.map (algebraMap ℝ ℂ) * star X * D.map (algebraMap ℝ ℂ) = X := h
    calc
      star X * D.map (algebraMap ℝ ℂ) + D.map (algebraMap ℝ ℂ) * X =
        star X * D.map (algebraMap ℝ ℂ) + D.map (algebraMap ℝ ℂ) *
          (-D.map (algebraMap ℝ ℂ) * star X * D.map (algebraMap ℝ ℂ)) := by rw [he]
      _ = 0 := by
        simp only [neg_mul, mul_neg, ← mul_assoc, hD, one_mul, add_neg_cancel]
  · intro h
    have hs : D.map (algebraMap ℝ ℂ) * star X * D.map (algebraMap ℝ ℂ) + X = 0 := by
      have h' := congrArg (fun T : Matrix J J ℂ ↦ D.map (algebraMap ℝ ℂ) * T) h
      simpa only [mul_add, ← mul_assoc, hD, one_mul, mul_zero] using h'
    have he := eq_neg_of_add_eq_zero_left hs
    change -D.map (algebraMap ℝ ℂ) * star X * D.map (algebraMap ℝ ℂ) = X
    simpa only [neg_mul, neg_neg] using congrArg Neg.neg he

def unitarySignatureRealPart (D : Matrix J J ℝ)
    (hDstar : star (D.map (algebraMap ℝ ℂ)) = D.map (algebraMap ℝ ℂ))
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)
    (X : Matrix J J ℂ) : unitarySignatureLie D :=
  ⟨(1 / 2 : ℂ) • (X + unitarySignatureConjugation D X), by
    apply (unitarySignatureConjugation_fixed_iff D hD _).mp
    rw [(unitarySignatureConjugation D).map_smulₛₗ, map_add,
      unitarySignatureConjugation_involutive D hDstar hD X]
    have hc : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
    rw [hc, add_comm]⟩

def unitarySignatureImagPart (D : Matrix J J ℝ)
    (hDstar : star (D.map (algebraMap ℝ ℂ)) = D.map (algebraMap ℝ ℂ))
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)
    (X : Matrix J J ℂ) : unitarySignatureLie D :=
  ⟨(-Complex.I / 2 : ℂ) • (X - unitarySignatureConjugation D X), by
    apply (unitarySignatureConjugation_fixed_iff D hD _).mp
    rw [(unitarySignatureConjugation D).map_smulₛₗ, map_sub,
      unitarySignatureConjugation_involutive D hDstar hD X]
    have hc : (starRingEnd ℂ) (-Complex.I / 2 : ℂ) = -(-Complex.I / 2 : ℂ) := by
      rw [map_div₀, map_neg, Complex.conj_I, map_ofNat]
      ring
    rw [hc]
    module⟩

theorem unitarySignature_matrix_eq_parts (D : Matrix J J ℝ)
    (hDstar : star (D.map (algebraMap ℝ ℂ)) = D.map (algebraMap ℝ ℂ))
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)
    (X : Matrix J J ℂ) :
    X = (unitarySignatureRealPart D hDstar hD X).val +
      Complex.I • (unitarySignatureImagPart D hDstar hD X).val := by
  change X = (1 / 2 : ℂ) • (X + unitarySignatureConjugation D X) +
    Complex.I • ((-Complex.I / 2 : ℂ) • (X - unitarySignatureConjugation D X))
  have hI : Complex.I * (-Complex.I / 2 : ℂ) = 1 / 2 := by norm_num [Complex.ext_iff]
  rw [smul_smul, hI]
  module

theorem unitarySignature_real_add_imag_eq_zero (D : Matrix J J ℝ)
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)
    (X Y : unitarySignatureLie D) (h : X.val + Complex.I • Y.val = 0) : X = 0 ∧ Y = 0 := by
  have hX : unitarySignatureConjugation D X.val = X.val :=
    (unitarySignatureConjugation_fixed_iff D hD X.val).mpr X.property
  have hY : unitarySignatureConjugation D Y.val = Y.val :=
    (unitarySignatureConjugation_fixed_iff D hD Y.val).mpr Y.property
  have h' : X.val - Complex.I • Y.val = 0 := by
    have he := congrArg (unitarySignatureConjugation D) h
    have hIc : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
    simpa only [map_add, map_smulₛₗ, hX, hY, map_zero,
      hIc, neg_smul, ← sub_eq_add_neg]
      using he
  have hx : X.val = 0 := by
    calc
      X.val = (1 / 2 : ℂ) • ((X.val + Complex.I • Y.val) +
          (X.val - Complex.I • Y.val)) := by module
      _ = 0 := by rw [h, h']; simp
  have hy : Y.val = 0 := by
    have hz : Complex.I • Y.val = 0 := by simpa only [hx, zero_add] using h
    exact (smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
  exact ⟨Subtype.ext hx, Subtype.ext hy⟩

end ClassicalFPP.SectionSix
