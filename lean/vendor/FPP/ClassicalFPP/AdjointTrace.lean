import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Determinant

noncomputable section

open Module
open scoped ComplexConjugate

namespace ClassicalFPP

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def basisConjugation (b : Basis ι ℂ V) [Finite ι] : V →ₛₗ[starRingEnd ℂ] V where
  toFun x := b.equivFun.symm fun i ↦ conj (b.equivFun x i)
  map_add' x y := by
    apply b.equivFun.injective
    ext i
    simp only [LinearEquiv.apply_symm_apply, Pi.add_apply, map_add]
  map_smul' c x := by
    apply b.equivFun.injective
    ext i
    simp [smul_eq_mul, map_mul]

private theorem basisConjugation_coordinate (b : Basis ι ℂ V) [Finite ι] (x : V) (i : ι) :
    b.repr (basisConjugation b x) i = conj (b.repr x i) := by
  simp only [← Basis.equivFun_apply]
  exact congrFun (b.equivFun.apply_symm_apply _) i

variable [FiniteDimensional ℂ V]

private theorem adjoint_toMatrix (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : H.SeparatingLeft)
    (A B : Module.End ℂ V) (h : ∀ x y, H (A x) y = H x (B y)) :
    ∃ (A' : Module.End ℂ V) (e : V ≃ₗ[ℂ] Module.Dual ℂ V),
      e.conj A' = B.dualMap ∧
      LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) A' =
        (LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) A).map (starRingEnd ℂ) := by
  classical
  let b := Module.finBasis ℂ V
  let c := basisConjugation b
  have hc (x : V) : c (c x) = x := by
    apply b.repr.injective
    ext i
    simp only [c, basisConjugation_coordinate, Complex.conj_conj]
  have hcb (i : Fin (Module.finrank ℂ V)) : c (b i) = b i := by
    apply b.repr.injective
    ext j
    by_cases e : i = j <;> simp [c, basisConjugation_coordinate, e]
  let A' : Module.End ℂ V := c.comp (A.comp c)
  let f : V →ₗ[ℂ] Module.Dual ℂ V := H.comp c
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h0 : c x = 0 := hH (c x) fun y ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
    simpa only [hc, map_zero] using congrArg c h0
  let e := f.linearEquivOfInjective hf Subspace.dual_finrank_eq.symm
  have hE (x y : V) : e (A' x) y = e x (B y) := by
    change H (c (c (A (c x)))) y = H (c x) (B y)
    rw [hc, h]
  have hconj : e.conj A' = B.dualMap := by
    apply LinearMap.ext
    intro k
    apply LinearMap.ext
    intro x
    change e (A' (e.symm k)) x = k (B x)
    simpa only [e.apply_symm_apply] using hE (e.symm k) x
  refine ⟨A', e, hconj, ?_⟩
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
  change b.repr (c (A (c (b j)))) i = conj (b.repr (A (b j)) i)
  rw [hcb]
  exact basisConjugation_coordinate b _ i

/-- Adjoint endomorphisms for a separating sesquilinear form have conjugate traces. -/
theorem trace_eq_conj_of_adjoint (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : H.SeparatingLeft)
    (A B : Module.End ℂ V) (h : ∀ x y, H (A x) y = H x (B y)) :
    LinearMap.trace ℂ V B = conj (LinearMap.trace ℂ V A) := by
  obtain ⟨A', e, he, hA⟩ := adjoint_toMatrix H hH A B h
  calc
    LinearMap.trace ℂ V B = LinearMap.trace ℂ _ B.dualMap :=
      (LinearMap.trace_transpose' B).symm
    _ = LinearMap.trace ℂ _ (e.conj A') := by rw [he]
    _ = LinearMap.trace ℂ V A' := LinearMap.trace_conj' A' e
    _ = conj (LinearMap.trace ℂ V A) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ V),
        LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ V), hA, Matrix.trace, Matrix.trace, map_sum]
      rfl

/-- Adjoint endomorphisms for a separating sesquilinear form have conjugate determinants. -/
theorem det_eq_conj_of_adjoint (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : H.SeparatingLeft)
    (A B : Module.End ℂ V) (h : ∀ x y, H (A x) y = H x (B y)) : B.det = conj A.det := by
  obtain ⟨A', e, he, hA⟩ := adjoint_toMatrix H hH A B h
  calc
    B.det = B.dualMap.det := (LinearMap.det_dualMap B).symm
    _ = (e.conj A').det := by rw [he]
    _ = A'.det := LinearMap.det_conj A' e
    _ = conj A.det := by
      rw [← LinearMap.det_toMatrix (Module.finBasis ℂ V) A',
        ← LinearMap.det_toMatrix (Module.finBasis ℂ V) A, hA]
      exact ((starRingEnd ℂ).map_det _).symm

/-- An isometry for a separating sesquilinear form has determinant of modulus one. -/
theorem conj_det_mul_det_eq_one (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : H.SeparatingLeft)
    (A : Module.End ℂ V) (h : ∀ x y, H (A x) (A y) = H x y) : conj A.det * A.det = 1 := by
  have hA : Function.Injective A := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply hH x
    intro y
    simpa only [LinearMap.mem_ker.mp hx, map_zero, LinearMap.zero_apply] using (h x y).symm)
  let e := LinearEquiv.ofInjectiveEndo A hA
  have he (y : V) : A (e.symm y) = y := e.apply_symm_apply y
  have h' (x y : V) : H (A x) y = H x (e.symm y) := by
    have hy := h x (e.symm y)
    rwa [he] at hy
  have hid : e.symm.toLinearMap.comp A = LinearMap.id := LinearMap.ext e.symm_apply_apply
  rw [← det_eq_conj_of_adjoint H hH A e.symm.toLinearMap h', ← LinearMap.det_comp, hid, LinearMap.det_id]

end ClassicalFPP

