import ClassicalFPP.ComplexPointFamily
import ClassicalFPP.ConjugateComodule
import ClassicalFPP.ComplexCoordinateConjugation
import ClassicalFPP.SeparatingPointRestriction
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

universe u

variable {A₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V]

private abbrev hermitianConjugateLinearMap
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : ConjugateSpace V →ₗ[ℂ] V →ₗ[ℂ] ℂ where
  toFun v := b v.val
  map_add' v w := by
    ext x
    change b (v.val + w.val) x = b v.val x + b w.val x
    simp
  map_smul' a v := by
    ext x
    change b (conj a • v.val) x = a • b v.val x
    rw [map_smulₛₗ, Complex.conj_conj]
    rfl

private abbrev hermitianTensorFunctional
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : (ConjugateSpace V ⊗[ℂ] V) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (hermitianConjugateLinearMap b)

private theorem hermitianTensorFunctional_tmul
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v w : V) :
    hermitianTensorFunctional b (ConjugateSpace.of V v ⊗ₜ[ℂ] w) = b v w := rfl

/-- Complex conjugation fixes each point obtained by complexifying a real
point of the coordinate algebra. -/
theorem complexificationConjugation_fixed_realPoint (k : A₀ →ₐ[ℝ] ℝ) :
    (CoordinateConjugation.complexification A₀).point
      (toConv (complexPoint A₀ k)) = toConv (complexPoint A₀ k) := by
  apply WithConv.ofConv_injective
  ext x
  simp [CoordinateConjugation.point_apply,
    CoordinateConjugation.complexification_tmul, complexPoint_tmul]

/-- Invariance at a separating family of points fixed by the coordinate
conjugation implies invariance at every conjugate pair of algebraic points. -/
theorem hermitian_at_complexPoints_of_fixedPoints
    {B : Type*} [CommRing B] [HopfAlgebra ℂ B] {K : Type*}
    (γ : CoordinateConjugation B)
    (c : TauCeti.Comodule ℂ B V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (ε : K → WithConv (B →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hfixed : ∀ k, γ.point (ε k) = ε k)
    (hreal : ∀ k v w,
      b (atPoint (ε k).ofConv c v) (atPoint (ε k).ofConv c w) = b v w)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : V) :
    b (atPoint (γ.point p).ofConv c v) (atPoint p.ofConv c w) = b v w := by
  have hB : AlgebraicPointsSeparate B := fun a z h ↦ hsep a z (fun k ↦ h (ε k).ofConv)
  let e := ConjugateSpace.of V
  letI : TauCeti.Comodule ℂ B (ConjugateSpace V) :=
    conjugateCoaction γ c hB
  letI : TauCeti.Comodule ℂ B V := c
  letI : TauCeti.Comodule ℂ B (ConjugateSpace V ⊗[ℂ] V) :=
    TauCeti.Comodule.tensor ℂ B (ConjugateSpace V) V
  letI : TauCeti.Comodule ℂ B ℂ :=
    TauCeti.Comodule.trivial (R := ℂ) (C := B) (M := ℂ)
  let F := hermitianTensorFunctional b
  have htriv (q : B →ₐ[ℂ] ℂ) (z : ℂ) :
      atPoint q (inferInstance : TauCeti.Comodule ℂ B ℂ) z = z := by
    change LinearMap.tensorComponent q.toLinearMap
      (z ⊗ₜ[ℂ] (1 : B)) = z
    simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  have hpoint (k : K) (z : ConjugateSpace V ⊗[ℂ] V) :
      F (atPoint (ε k).ofConv inferInstance z) =
        atPoint (ε k).ofConv (inferInstance : TauCeti.Comodule ℂ B ℂ) (F z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
        obtain ⟨x, rfl⟩ := e.surjective x
        simp only [atPoint_tensor, htriv]
        change hermitianTensorFunctional b
          (atPoint (ε k).ofConv (conjugateCoaction γ c hB) (e x) ⊗ₜ[ℂ]
            atPoint (ε k).ofConv c y) =
          hermitianTensorFunctional b (e x ⊗ₜ[ℂ] y)
        rw [conjugateCoaction_atPoint,
          hfixed]
        simp only [hermitianTensorFunctional_tmul]
        exact hreal k x y
  have hcol := colinear_of_separatingPoints
    (fun k ↦ (ε k).ofConv) hsep F hpoint
  have hp := atPoint_natural p.ofConv F hcol (e v ⊗ₜ[ℂ] w)
  simp only [atPoint_tensor, htriv] at hp
  change hermitianTensorFunctional b (e v ⊗ₜ[ℂ] w) =
    hermitianTensorFunctional b
      (atPoint p.ofConv (conjugateCoaction γ c hB) (e v) ⊗ₜ[ℂ]
        atPoint p.ofConv c w) at hp
  rw [conjugateCoaction_atPoint] at hp
  simpa only [e, hermitianTensorFunctional_tmul] using hp.symm

/-- Invariance at a separating family of real points implies invariance at
every conjugate pair of complex algebraic points. -/
theorem hermitian_at_complexPoints_of_realPoints
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hsep : SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))
    (hreal : ∀ (k : A₀ →ₐ[ℝ] ℝ) v w,
      b (atPoint (complexPoint A₀ k) c v)
        (atPoint (complexPoint A₀ k) c w) = b v w)
    (_hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (p : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (v w : V) :
    b (atPoint ((CoordinateConjugation.complexification A₀).point p).ofConv c v)
      (atPoint p.ofConv c w) = b v w := by
  exact hermitian_at_complexPoints_of_fixedPoints (CoordinateConjugation.complexification A₀) c b
    (fun k : A₀ →ₐ[ℝ] ℝ ↦ toConv (complexPoint A₀ k)) hsep
    complexificationConjugation_fixed_realPoint hreal p v w

end ClassicalFPP
