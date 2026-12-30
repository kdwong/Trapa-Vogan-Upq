import ClassicalFPP.SectionTenRegularForm
import ClassicalFPP.CompactHopfIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Positive definiteness of the Haar form on a compact coordinate algebra. -/
noncomputable section
open WithConv MeasureTheory TopologicalSpace
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.SectionTen
open RationalComodule CompactHecke ABPTV

variable {A K : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  (γ : CoordinateConjugation A) (ε : K →* Points A)
  (hc : ∀ a, Continuous fun k ↦ (ε k).ofConv a)
  (hsep : ∀ a b, (∀ k, (ε k).ofConv a = (ε k).ofConv b) → a = b)
  (hcj : ∀ k a, (ε k).ofConv (γ.equiv a) = conj ((ε k).ofConv a))

include hsep hcj in
/-- A nonzero regular function has strictly positive squared norm on
some open set of the compact real points. -/
theorem haar_positive (x : A) (hx : x ≠ 0) :
    0 < (regularForm γ (compactIntegral ε hc).ofConv x x).re := by
  let μ : Measure K :=
    Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts K)
  letI : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_haarMeasure _
  have hk : ∃ k, (ε k).ofConv x ≠ 0 := by
    by_contra! hz
    exact hx (hsep x 0 fun k ↦ (hz k).trans (map_zero _).symm)
  obtain ⟨k,hk⟩ := hk
  let f : K → ℂ := fun t ↦ (ε t).ofConv (γ.equiv x * x)
  have he (t : K) : (f t).re = Complex.normSq ((ε t).ofConv x) := by
    unfold f
    rw [map_mul,hcj,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  have hcont : Continuous f := hc _
  have hi := hcont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  change 0 < (∫ t, f t ∂μ).re
  have hre : (∫ t, f t ∂μ).re = ∫ t, (f t).re ∂μ := (integral_re hi).symm
  rw [hre]
  exact integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hcont)
    ((Complex.continuous_re.comp hcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun t ↦ by change 0 ≤ (f t).re; rw [he]; exact Complex.normSq_nonneg _)
    (show (f k).re ≠ 0 by rw [he]; exact (Complex.normSq_pos.mpr hk).ne')

end ClassicalFPP.SectionTen
