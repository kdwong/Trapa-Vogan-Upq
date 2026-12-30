import Mathlib.Algebra.Polynomial.Module.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import ClassicalFPP.RetainedLieResults

noncomputable section

open Polynomial UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {T V L : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing L] [LieAlgebra ℂ L]

/-- An affine action on Lie generators acts polynomially on every fixed
enveloping-algebra expression. -/
theorem exists_polynomialModule_enveloping_eval (r : T → ℝ)
    (ρ : T → UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ V)
    (A B : L → Module.End ℂ V) (ha : ∀ t X, ρ t (ι ℂ X) = A X + (r t : ℂ) • B X)
    (D : UniversalEnvelopingAlgebra ℂ L) (f : PolynomialModule ℂ V) :
    ∃ p : PolynomialModule ℂ V, ∀ t,
      PolynomialModule.eval (r t : ℂ) p = ρ t D (PolynomialModule.eval (r t : ℂ) f) := by
  induction D using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing f with
  | «ι» X =>
    refine ⟨PolynomialModule.map ℂ (A X) f + (Polynomial.X : ℂ[X]) •
      PolynomialModule.map ℂ (B X) f, ?_⟩
    intro t
    rw [ha]
    simp
  | algebraMap c => exact ⟨c • f, fun t ↦ by rw [(ρ t).commutes]; simp⟩
  | add D E hD hE =>
    obtain ⟨p, hp⟩ := hD f
    obtain ⟨q, hq⟩ := hE f
    exact ⟨p + q, fun t ↦ by simp [hp t, hq t]⟩
  | mul D E hD hE =>
    obtain ⟨p, hp⟩ := hE f
    obtain ⟨q, hq⟩ := hD p
    exact ⟨q, fun t ↦ by rw [hq, hp, map_mul, Module.End.mul_apply]⟩

private theorem eval_equivPolynomial_complex (f : PolynomialModule ℂ ℂ) (z : ℂ) :
    (PolynomialModule.equivPolynomial f).eval z = PolynomialModule.eval z f := by
  induction f using PolynomialModule.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single n c => simp [smul_eq_mul, mul_comm]

section Gram

variable {g₀ U : Type*} [LieRing g₀] [LieAlgebra ℝ g₀]
  [AddCommGroup U] [Module ℂ U] {J : T → Type*} [∀ t, AddCommGroup (J t)]
  [∀ t, Module ℂ (J t)]

local notation "𝔤" => (ℂ ⊗[ℝ] g₀)
local notation "𝒰" => UniversalEnvelopingAlgebra ℂ 𝔤

/-- The projected Gram identity in Theorem 3.12. The quotient map is used only
on the submodule on which the invariant form pulls back. -/
theorem deformation_projected_gram_polynomial (r : T → ℝ)
    (ρ : T → 𝒰 →ₐ[ℂ] Module.End ℂ V)
    (A B : 𝔤 → Module.End ℂ V) (ha : ∀ t X, ρ t (ι ℂ X) = A X + (r t : ℂ) • B X)
    (S : T → Submodule ℂ V) (q : ∀ t, S t →ₗ[ℂ] J t)
    (H : ∀ t, J t →ₗ⋆[ℂ] J t →ₗ[ℂ] ℂ)
    (j : U →ₗ[ℂ] V) (P : Module.End ℂ V) (P₀ : V →ₗ[ℂ] U)
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    (hj : ∀ t u, j u ∈ S t) (hS : ∀ t D x, x ∈ S t → ρ t D x ∈ S t)
    (hP : ∀ t x, x ∈ S t → P x ∈ S t) (hid : ∀ x, P (P x) = P x)
    (horth : ∀ t (x y : S t),
      H t (q t ⟨P x, hP t x x.property⟩) (q t y) =
        H t (q t x) (q t ⟨P y, hP t y y.property⟩))
    (hinv : ∀ t D (x y : S t),
      H t (q t ⟨ρ t D x, hS t D x x.property⟩) (q t y) =
        H t (q t x) (q t ⟨ρ t (complexEnvelopingAdjoint g₀ D) y, hS t _ y y.property⟩))
    (hbase : ∀ t u (x : S t), H t (q t ⟨j u, hj t u⟩) (q t x) = b u (P₀ x))
    (D E : 𝒰) (u v : U) :
    ∃ p : ℂ[X], ∀ t,
      let w (F : 𝒰) (z : U) := q t ⟨P (ρ t F (j z)), hP t _ (hS t F _ (hj t z))⟩
      H t (w D u) (w E v) = b u (P₀ (ρ t (complexEnvelopingAdjoint g₀ D) (P (ρ t E (j v))))) ∧
      H t (w D u) (w E v) = p.eval (r t : ℂ) := by
  obtain ⟨f, hf⟩ := exists_polynomialModule_enveloping_eval r ρ A B ha E
    (PolynomialModule.single ℂ 0 (j v))
  obtain ⟨g, hg⟩ := exists_polynomialModule_enveloping_eval r ρ A B ha
    (complexEnvelopingAdjoint g₀ D) (PolynomialModule.map ℂ P f)
  let l := (b u).comp P₀
  refine ⟨PolynomialModule.equivPolynomial (PolynomialModule.map ℂ l g), fun t ↦ ?_⟩
  let x : S t := ⟨ρ t D (j u), hS t D _ (hj t u)⟩
  let y : S t := ⟨P (ρ t E (j v)), hP t _ (hS t E _ (hj t v))⟩
  have hy : (⟨P y, hP t y y.property⟩ : S t) = y := Subtype.ext (hid (ρ t E (j v)))
  have he := (horth t x y).trans (congrArg (fun z : S t ↦ H t (q t x) (q t z)) hy)
  have hh := (hinv t D ⟨j u, hj t u⟩ y).trans
      (hbase t u ⟨ρ t (complexEnvelopingAdjoint g₀ D) (P (ρ t E (j v))), hS t _ _ (hP t _
        (hS t E _ (hj t v)))⟩)
  refine ⟨he.trans hh, (he.trans hh).trans ?_⟩
  have hl : PolynomialModule.eval (r t : ℂ) (PolynomialModule.map ℂ l g) =
      l (PolynomialModule.eval (r t : ℂ) g) := by
    simpa using PolynomialModule.eval_map ℂ l g (r t : ℂ)
  rw [eval_equivPolynomial_complex, hl, hg, PolynomialModule.eval_map', hf,
    PolynomialModule.eval_single, pow_zero, one_smul]
  rfl

end Gram

end ClassicalFPP
