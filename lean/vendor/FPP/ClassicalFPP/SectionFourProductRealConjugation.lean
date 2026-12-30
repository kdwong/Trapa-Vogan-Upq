import ClassicalFPP.ProductPointEquivalence
import ClassicalFPP.ComplexCoordinateConjugation
import ClassicalFPP.CoordinateTangentConjugation
import ClassicalFPP.ProductCoordinateTangent

noncomputable section
open WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

theorem coordinatePoint_pull_conjugation
    {C D : Type*} [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    (f : C →ₐc[ℂ] D) (γC : CoordinateConjugation C) (γD : CoordinateConjugation D)
    (hf : ∀ x, f (γC.equiv x) = γD.equiv (f x))
    (p : WithConv (D →ₐ[ℂ] ℂ)) :
    γC.point (toConv (p.ofConv.comp f.toAlgHom)) =
      toConv ((γD.point p).ofConv.comp f.toAlgHom) := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  change conj (p.ofConv (f (γC.equiv x))) = conj (p.ofConv (γD.equiv (f x)))
  rw [hf]

theorem coordinateTangentMap_conjugation_of_intertwines
    {C D : Type*} [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    (f : C →ₐc[ℂ] D) (γC : CoordinateConjugation C) (γD : CoordinateConjugation D)
    (hf : ∀ x, f (γC.equiv x) = γD.equiv (f x))
    (Z : AlgebraicGroupLieAlgebra ℂ D) :
    coordinateTangentMap f (γD.tangent Z) = γC.tangent (coordinateTangentMap f Z) := by
  apply (tangentFunctional_injective (A := C))
  apply LinearMap.ext
  intro x
  have ht (Y : AlgebraicGroupLieAlgebra ℂ D) (a : C) :
      tangentFunctional C (coordinateTangentMap f Y) a = tangentFunctional D Y (f a) :=
    LinearMap.congr_fun (coordinateTangentMap_functional f Y) a
  calc
    _ = tangentFunctional D (γD.tangent Z) (f x) := ht _ _
    _ = conj (tangentFunctional D Z (γD.equiv (f x))) :=
      (LinearMap.congr_fun (γD.functional_tangent Z) (f x)).symm
    _ = conj (tangentFunctional D Z (f (γC.equiv x))) := by rw [hf]
    _ = conj (tangentFunctional C (coordinateTangentMap f Z) (γC.equiv x)) := by rw [ht]
    _ = _ := LinearMap.congr_fun (γC.functional_tangent (coordinateTangentMap f Z)) x

variable (A₁ A₂ : Type*) [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]

theorem productCoordinateInl_conjugation (x : ℂ ⊗[ℝ] A₁) :
    productCoordinateInl A₁ A₂ ((CoordinateConjugation.complexification A₁).equiv x) =
      (CoordinateConjugation.complexification (A₁ ⊗[ℝ] A₂)).equiv (productCoordinateInl A₁ A₂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z a =>
    have hi (w : ℂ) : productCoordinateInl A₁ A₂ (w ⊗ₜ[ℝ] a) =
        w ⊗ₜ[ℝ] (a ⊗ₜ[ℝ] (1 : A₂)) := by
      simp [productCoordinateInl, Bialgebra.unitBialgHom]
    rw [CoordinateConjugation.complexification_tmul, hi, hi,
      CoordinateConjugation.complexification_tmul]

theorem productCoordinateInr_conjugation (x : ℂ ⊗[ℝ] A₂) :
    productCoordinateInr A₁ A₂ ((CoordinateConjugation.complexification A₂).equiv x) =
      (CoordinateConjugation.complexification (A₁ ⊗[ℝ] A₂)).equiv (productCoordinateInr A₁ A₂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z a =>
    have hi (w : ℂ) : productCoordinateInr A₁ A₂ (w ⊗ₜ[ℝ] a) =
        w ⊗ₜ[ℝ] ((1 : A₁) ⊗ₜ[ℝ] a) := by
      simp [productCoordinateInr, Bialgebra.unitBialgHom]
    rw [CoordinateConjugation.complexification_tmul, hi, hi,
      CoordinateConjugation.complexification_tmul]

/-- The real involution on product points is the product of the
original real involutions on the two factors. -/
theorem productPoint_real_conjugation
    (p : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (q : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) :
    (CoordinateConjugation.complexification (A₁ ⊗[ℝ] A₂)).point
        ((productPointEquiv A₁ A₂).symm (p, q)) =
      (productPointEquiv A₁ A₂).symm
        ((CoordinateConjugation.complexification A₁).point p,
          (CoordinateConjugation.complexification A₂).point q) := by
  let k := (productPointEquiv A₁ A₂).symm (p, q)
  have hp : toConv (k.ofConv.comp (productCoordinateInl A₁ A₂).toAlgHom) = p := by
    have he := congrArg Prod.fst ((productPointEquiv A₁ A₂).apply_symm_apply (p, q))
    exact he
  have hq : toConv (k.ofConv.comp (productCoordinateInr A₁ A₂).toAlgHom) = q := by
    have he := congrArg Prod.snd ((productPointEquiv A₁ A₂).apply_symm_apply (p, q))
    exact he
  apply (productPointEquiv A₁ A₂).injective
  rw [MulEquiv.apply_symm_apply]
  apply Prod.ext
  · have he := coordinatePoint_pull_conjugation (productCoordinateInl A₁ A₂)
      (CoordinateConjugation.complexification A₁)
      (CoordinateConjugation.complexification (A₁ ⊗[ℝ] A₂))
      (productCoordinateInl_conjugation A₁ A₂) k
    rw [hp] at he
    exact he.symm
  · have he := coordinatePoint_pull_conjugation (productCoordinateInr A₁ A₂)
      (CoordinateConjugation.complexification A₂)
      (CoordinateConjugation.complexification (A₁ ⊗[ℝ] A₂))
      (productCoordinateInr_conjugation A₁ A₂) k
    rw [hq] at he
    exact he.symm

end ClassicalFPP.SectionFour
