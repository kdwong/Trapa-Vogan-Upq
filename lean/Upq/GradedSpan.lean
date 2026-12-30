import Upq.PrincipalSymbol
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
namespace Upq.Kernel
open Polynomial

/-- Project a span of homogeneous functions onto one degree by rescaling.
A linear form vanishing in that degree has zero coefficient there. -/
theorem graded_span {V : Type} [AddCommGroup V] [Module ℂ V] (T : ℂ → V →ₗ[ℂ] V)
    (S : ℕ → Set V) (hS : ∀ d, ∀ v ∈ S d, ∀ t : ℂ, T t v = t^d • v)
    {n : ℕ} {z : V} (hz : ∀ t : ℂ, T t z = t^n • z)
    (h : z ∈ Submodule.span ℂ {v | ∃ d, v ∈ S d}) : z ∈ Submodule.span ℂ (S n) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  have aux : ∃ P : Polynomial ℂ, (∀ t, P.eval t = φ (T t z)) ∧ P.coeff n = 0 := by
    clear hz
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨d,hd⟩ := hv
      refine ⟨monomial d (φ v), fun t ↦ ?_, ?_⟩
      · rw [eval_monomial, hS d v hd, map_smul, smul_eq_mul, mul_comm]
      · by_cases he : d = n
        · subst d
          rw [coeff_monomial,if_pos rfl]
          exact (Submodule.mem_dualAnnihilator _).mp hφ v (Submodule.subset_span hd)
        simp [coeff_monomial,he]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P,hP,hp⟩ := hx
      obtain ⟨Q,hQ,hq⟩ := hy
      exact ⟨P+Q, by simp [hP,hQ,hp,hq]⟩
    | smul a x _ hx =>
      obtain ⟨P,hP,hp⟩ := hx
      exact ⟨a • P, by simp [eval_smul,hP,hp]⟩
  obtain ⟨P,hP,hp⟩ := aux
  have e : P = monomial n (φ z) := by
    apply Polynomial.funext
    intro t
    rw [hP,hz,map_smul,smul_eq_mul,eval_monomial,mul_comm]
  simpa [e,coeff_monomial] using hp

theorem Homogeneous.rescale {p q n : ℕ} {f : Mat p q → ℂ} (hf : Homogeneous n f)
    (t : ℂ) (X : Mat p q) : f (t • X) = t^n * f X := by
  induction hf with
  | constant | zero | entry => simp
  | add _ _ ih ik => simp only [ih,ik,mul_add]
  | mul _ _ ih ik => simp only [ih,ik,pow_add]; ring

end Upq.Kernel
