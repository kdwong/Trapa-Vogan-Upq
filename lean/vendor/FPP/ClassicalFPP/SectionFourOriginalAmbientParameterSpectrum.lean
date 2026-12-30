import ClassicalFPP.SectionFourSymplecticWeylSpectrum
import ClassicalFPP.SectionFourOriginalInvariantForm
import ClassicalFPP.SectionFourOriginalLowestCartan
import ClassicalFPP.InfinitesimalCharacter

/-! The absolute native spectrum of the actual ambient infinitesimal character. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

/-- Absolute real parts of the parameter coefficients, retaining multiplicities. -/
def coordinateAbsoluteRealSpectrum (e : Basis I ℂ V) (x : V) : Multiset ℝ :=
  Finset.univ.val.map (fun i ↦ |(e.repr x i).re|)

private theorem sqrt_real_coordinate_square (z : ℂ) (hz : z.im = 0) :
    Real.sqrt (z ^ 2).re = |z.re| := by
  have he : (z ^ 2).re = z.re ^ 2 := by simp [pow_two, Complex.mul_re, hz]
  rw [he, Real.sqrt_sq_eq_abs]

/-- Equality of all squared complex coordinates with a real parameter
implies reality and equality of the full absolute real spectra. -/
theorem coordinateSquares_real_and_absolute (e : Basis I ℂ V) (x y : V)
    (h : symplecticCoordinateSquares e x = symplecticCoordinateSquares e y)
    (hy : ∀ i, (e.repr y i).im = 0) :
    (∀ i, (e.repr x i).im = 0) ∧
      coordinateAbsoluteRealSpectrum e x = coordinateAbsoluteRealSpectrum e y := by
  have hx (i : I) : (e.repr x i).im = 0 := by
    have hm : e.repr x i ^ 2 ∈ symplecticCoordinateSquares e x :=
      Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rw [h] at hm
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    rcases eq_or_eq_neg_of_sq_eq_sq (e.repr x i) (e.repr y j) hj.symm with he | he
    · rw [he, hy j]
    · rw [he, Complex.neg_im, hy j, neg_zero]
  refine ⟨hx, ?_⟩
  have hm := congrArg (Multiset.map (fun z : ℂ ↦ Real.sqrt z.re)) h
  simpa only [symplecticCoordinateSquares, coordinateAbsoluteRealSpectrum,
    Multiset.map_map, Function.comp_def, sqrt_real_coordinate_square _ (hx _),
    sqrt_real_coordinate_square _ (hy _)] using hm

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (n : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance complexKilling (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "C" => originalLowestPositiveCartan n μ hμ
local notation "e" => originalNativeFullWeightBasis n

/-- Equality of the actual ambient central characters preserves the
entire multiset of squared original native parameter coefficients. -/
theorem originalNative_centralCharacter_coordinateSquares
    (ψ Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (h : (C).centralCharacter ψ = (C).centralCharacter Λ) :
    symplecticCoordinateSquares (e) ψ = symplecticCoordinateSquares (e) Λ := by
  obtain ⟨w, hw⟩ := ((C).centralCharacter_eq_iff ψ Λ).mp h
  have hr : Set.range (C).rootSystem.root = symplecticCoordinateRoots (e) :=
    originalNativeFull_rootSystem_range n
  exact (congrArg (symplecticCoordinateSquares (e)) hw).trans
    (symplecticCoordinateSquares_weyl (C).rootSystem (e) hr w Λ)

/-- A real ambient infinitesimal parameter determines the same real
absolute native spectrum on every parameter with that central character.
Reality of the latter parameter is a conclusion. -/
theorem originalNative_centralCharacter_real_absoluteSpectrum
    (ψ Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (h : (C).centralCharacter ψ = (C).centralCharacter Λ)
    (hΛ : ∀ i, ((e).repr Λ i).im = 0) :
    (∀ i, ((e).repr ψ i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (e) ψ = coordinateAbsoluteRealSpectrum (e) Λ := by
  exact coordinateSquares_real_and_absolute (e) ψ Λ
    (originalNative_centralCharacter_coordinateSquares n μ hμ ψ Λ h) hΛ

end ClassicalFPP.SectionFour
