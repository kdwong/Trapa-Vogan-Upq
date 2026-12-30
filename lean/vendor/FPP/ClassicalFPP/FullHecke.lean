import ClassicalFPP.HeckeRightOperators
import ClassicalFPP.CompactHeckeCoefficients

noncomputable section

open WithConv
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.FullHecke

variable {C U : Type*} [CommRing C] [HopfAlgebra ℂ C] [Ring U] [Algebra ℂ U]

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "T" => U ⊗[ℂ] C⋆

/-- Multiplication by coordinate coefficients on the full convolution dual. -/
def coefficient : C⋆ →ₗ[ℂ] C →ₗ[ℂ] C⋆ where
  toFun := CompactHecke.multiplyCoefficient
  map_add' _ _ := LinearMap.ext fun _ ↦ WithConv.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := LinearMap.ext fun _ ↦ WithConv.ext (LinearMap.ext fun _ ↦ rfl)

@[simp] theorem coefficient_apply (f : C⋆) (a : C) :
    coefficient f a = CompactHecke.multiplyCoefficient f a := rfl

theorem coefficient_one (f : C⋆) : coefficient f 1 = f := by
  apply WithConv.ext
  exact LinearMap.ext fun b ↦ by
    change f (1 * b) = f b
    rw [one_mul]

theorem coefficient_comp (f : C⋆) (a b : C) :
    coefficient (coefficient f a) b = coefficient f (a * b) := by
  apply WithConv.ext
  exact LinearMap.ext fun x ↦ by
    change f (a * (b * x)) = f ((a * b) * x)
    rw [mul_assoc]

theorem coefficient_mul (f g : C⋆) (a : C) :
    coefficient (f * g) a = LinearMap.mul' ℂ C⋆
      (TensorProduct.map (coefficient f) (coefficient g) (Coalgebra.comul (R := ℂ) a)) := by
  let r := Coalgebra.Repr.arbitrary ℂ a
  rw [← r.eq, map_sum, map_sum]
  simpa only [TensorProduct.map_tmul, LinearMap.mul'_apply, coefficient_apply] using
    CompactHecke.multiplyCoefficient_mul f g r

theorem coefficient_pullback {B : Type*} [CommRing B] [HopfAlgebra ℂ B]
    (r : C →ₐc[ℂ] B) (f : WithConv (B →ₗ[ℂ] ℂ)) (a : C) :
    coefficient (CompactHecke.pullback r.toCoalgHom f) a =
      CompactHecke.pullback r.toCoalgHom (coefficient f (r a)) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  change f (r (a * b)) = f (r a * r b)
  rw [map_mul]

variable (adj : U →ₐ[ℂ] U ⊗[ℂ] C)

/-- The ordered multiplication on the enveloping algebra tensored with the full dual. -/
abbrev product : T →ₗ[ℂ] Module.End ℂ T :=
  HeckeOperators.tensorOperator (R := C⋆) adj coefficient

local notation "m" => product adj

theorem product_assoc
    (hcoassoc : ∀ u, TensorProduct.assoc ℂ U C C (adj.toLinearMap.rTensor C (adj u)) =
      (Coalgebra.comul (R := ℂ)).lTensor U (adj u))
    (x y z : T) : m (m x y) z = m x (m y z) := by
  have h := HeckeOperators.tensorOperator_mul_apply (C := C) (R := C⋆) adj coefficient hcoassoc
    coefficient_mul coefficient_comp x y
  exact LinearMap.congr_fun h z

theorem product_right_compact (x : T) (f : C⋆) :
    m x (1 ⊗ₜ[ℂ] f) = ((LinearMap.mul ℂ C⋆).flip f).lTensor U x := by
  rw [HeckeOperators.tensorOperator_apply_right (C := C) (R := C⋆) adj coefficient,
    HeckeOperators.rightEnveloping_one (C := C) (R := C⋆) adj coefficient coefficient_one,
    LinearMap.id_apply]

theorem product_right_enveloping (x : T) (u : U) :
    m x (u ⊗ₜ[ℂ] (1 : C⋆)) = HeckeOperators.rightEnveloping (R := C⋆) adj coefficient u x := by
  have h : (LinearMap.mul ℂ C⋆).flip (1 : C⋆) = LinearMap.id := LinearMap.ext fun a ↦ by
    simp only [LinearMap.flip_apply, LinearMap.mul_apply', mul_one, LinearMap.id_apply]
  rw [HeckeOperators.tensorOperator_apply_right (C := C) (R := C⋆) adj coefficient, h]
  simp only [LinearMap.lTensor_id, LinearMap.id_apply]

/-- The right change of order in the full dual follows from associativity. -/
theorem right_change_order
    (hcoassoc : ∀ u, TensorProduct.assoc ℂ U C C (adj.toLinearMap.rTensor C (adj u)) =
      (Coalgebra.comul (R := ℂ)).lTensor U (adj u))
    (x : T) (f : C⋆) (u : U) (s : Finset (U × C))
    (hs : adj u = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) :
    m (m x (1 ⊗ₜ[ℂ] f)) (u ⊗ₜ[ℂ] 1) =
      ∑ i ∈ s, m (m x (i.1 ⊗ₜ[ℂ] 1)) (1 ⊗ₜ[ℂ] coefficient f i.2) := by
  have h₁ : m (1 ⊗ₜ[ℂ] f) (u ⊗ₜ[ℂ] 1) =
      ∑ i ∈ s, i.1 ⊗ₜ[ℂ] coefficient f i.2 := by
    simpa only [one_mul, mul_one] using
      HeckeOperators.tensorOperator_tmul_apply (C := C) (R := C⋆) adj coefficient 1 u f 1 s hs
  rw [product_assoc adj hcoassoc, h₁, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [product_assoc adj hcoassoc, product_right_compact]
  simp only [LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.mul_apply', one_mul]

end ClassicalFPP.FullHecke

