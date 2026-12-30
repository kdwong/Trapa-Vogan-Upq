import ClassicalFPP.Inertia
import ClassicalFPP.HermitianRestriction
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

open Matrix
open scoped Topology ComplexOrder

namespace ClassicalFPP

variable {n T : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace T]

/-- The sesquilinear form represented by a complex matrix. -/
def matrixSesquilinear (A : Matrix n n ℂ) : (n → ℂ) →ₗ⋆[ℂ] (n → ℂ) →ₗ[ℂ] ℂ :=
  Matrix.toLinearMapₛₗ₂' ℂ (starRingEnd ℂ) (RingHom.id ℂ) A

theorem matrixSesquilinear_apply (A : Matrix n n ℂ) (v w : n → ℂ) :
    matrixSesquilinear A v w = star v ⬝ᵥ (A *ᵥ w) := by
  simp only [matrixSesquilinear, Matrix.toLinearMapₛₗ₂'_apply, dotProduct, mulVec,
    starRingEnd_apply, RingHom.id_apply, smul_eq_mul, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matrixSesquilinear_symm {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (matrixSesquilinear A).IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  simp only [matrixSesquilinear_apply, starRingEnd_apply]
  rw [← star_dotProduct_star, Matrix.star_mulVec, hA.eq, dotProduct_mulVec, star_star]

/-- The real quadratic form underlying a Hermitian matrix. -/
def matrixRealQuadratic (A : Matrix n n ℂ) : QuadraticForm ℝ (n → ℂ) :=
  (hermitianRealPart (matrixSesquilinear A)).toQuadraticMap

@[simp] theorem matrixRealQuadratic_apply (A : Matrix n n ℂ) (v : n → ℂ) :
    matrixRealQuadratic A v = (star v ⬝ᵥ (A *ᵥ v)).re := matrixSesquilinear_apply A v v ▸ rfl

/-- The real radical of a Hermitian matrix is its complex kernel with scalars restricted. -/
theorem matrixRealQuadratic_radical {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (matrixRealQuadratic A).radical = (LinearMap.ker A.mulVecLin).restrictScalars ℝ := by
  let b := matrixSesquilinear A
  have hs := matrixSesquilinear_symm hA
  have hsym : ∀ v w, hermitianRealPart b v w = hermitianRealPart b w v :=
    fun v w ↦ by simpa using congrArg Complex.re (hs.eq v w)
  rw [matrixRealQuadratic, QuadraticMap.radical_eq_ker_associated,
    QuadraticMap.associated_left_inverse ℝ hsym]
  ext v
  change (hermitianRealPart b v = 0) ↔ A *ᵥ v = 0
  simp only [LinearMap.ext_iff, hermitianRealPart_apply, LinearMap.zero_apply]
  constructor
  · intro hv
    have hb (w : n → ℂ) : b v w = 0 := by
      apply Complex.ext (hv w)
      have hi := hv (Complex.I • w)
      simpa using hi
    have hzero : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
      rw [← matrixSesquilinear_apply]
      exact hs.eq_iff.mpr (hb (A *ᵥ v))
    exact dotProduct_star_self_eq_zero.mp hzero
  · intro hv w
    have he : b w v = 0 := by simp [b, matrixSesquilinear_apply, hv]
    exact congrArg Complex.re (hs.eq_iff.mpr he)

theorem matrixRealQuadratic_continuous (A : T → Matrix n n ℂ) (hc : Continuous A) :
    Continuous fun p : T × (n → ℂ) ↦ matrixRealQuadratic (A p.1) p.2 := by
  simp only [matrixRealQuadratic_apply]
  exact Complex.continuous_re.comp (continuous_snd.star.dotProduct
    ((hc.comp continuous_fst).matrix_mulVec continuous_snd))

theorem matrixRealQuadratic_radical_finrank {A : Matrix n n ℂ} (hh : A.IsHermitian) :
    Module.finrank ℝ (matrixRealQuadratic A).radical = 2 * (Fintype.card n - A.rank) := by
  rw [matrixRealQuadratic_radical hh]
  change Module.finrank ℝ (LinearMap.ker A.mulVecLin) = _
  rw [finrank_real_of_complex]
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi] at hd
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = _ at hd
  congr 1
  omega

/-- Both inertia indices of the underlying real form are locally constant. -/
theorem hermitian_inertia_locallyConstant (A : T → Matrix n n ℂ) (hc : Continuous A)
    (hh : ∀ t, (A t).IsHermitian) (r : ℕ) (hr : ∀ t, (A t).rank = r) (t : T) :
    ∀ᶠ u in 𝓝 t,
      sigPos (matrixRealQuadratic (A u)) = sigPos (matrixRealQuadratic (A t)) ∧
      sigNeg (matrixRealQuadratic (A u)) = sigNeg (matrixRealQuadratic (A t)) :=
  inertia_locallyConstant (fun u ↦ matrixRealQuadratic (A u))
    (matrixRealQuadratic_continuous A hc) (2 * (Fintype.card n - r))
    (fun u ↦ by rw [matrixRealQuadratic_radical_finrank (hh u), hr u]) t

/-- Both inertia indices are constant throughout a connected parameter space. -/
theorem hermitian_inertia_eq_of_preconnected [PreconnectedSpace T]
    (A : T → Matrix n n ℂ) (hc : Continuous A)
    (hh : ∀ t, (A t).IsHermitian) (r : ℕ) (hr : ∀ t, (A t).rank = r) (s t : T) :
    sigPos (matrixRealQuadratic (A s)) = sigPos (matrixRealQuadratic (A t)) ∧
    sigNeg (matrixRealQuadratic (A s)) = sigNeg (matrixRealQuadratic (A t)) :=
  inertia_eq_of_preconnected (fun u ↦ matrixRealQuadratic (A u))
    (matrixRealQuadratic_continuous A hc) (2 * (Fintype.card n - r))
    (fun u ↦ by rw [matrixRealQuadratic_radical_finrank (hh u), hr u]) s t

end ClassicalFPP
