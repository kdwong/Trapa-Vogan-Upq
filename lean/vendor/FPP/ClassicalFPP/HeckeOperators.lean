import SharedGK.Modules.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.HeckeOperators

variable {C U R : Type*} [CommRing C] [Bialgebra ℂ C]
  [Ring U] [Algebra ℂ U] [NonUnitalRing R] [Module ℂ R]

local notation "T" => U ⊗[ℂ] R
local notation "E" => Module.End ℂ T

/-- The enveloping-algebra operator is left multiplication on the first tensor factor. -/
def leftEnveloping : U →ₗ[ℂ] E :=
  (LinearMap.rTensorHom R).comp (LinearMap.mul ℂ U)

@[simp] theorem leftEnveloping_tmul (u v : U) (f : R) :
    leftEnveloping u (v ⊗ₜ[ℂ] f) = (u * v) ⊗ₜ[ℂ] f := rfl

theorem leftEnveloping_mul (u v : U) :
    (leftEnveloping (R := R) (u * v)) = leftEnveloping u * leftEnveloping v := by
  apply TensorProduct.ext'
  intro w f
  change leftEnveloping (u * v) (w ⊗ₜ[ℂ] f) =
    leftEnveloping u (leftEnveloping v (w ⊗ₜ[ℂ] f))
  simp only [leftEnveloping_tmul, mul_assoc]

variable [SMulCommClass ℂ R R] [IsScalarTower ℂ R R]
  (δ : U →ₐ[ℂ] U ⊗[ℂ] C) (c : R →ₗ[ℂ] C →ₗ[ℂ] R)

private def convolutionBilinear (f : R) : U →ₗ[ℂ] R →ₗ[ℂ] T :=
  LinearMap.mk₂ ℂ
    (fun u g ↦ TensorProduct.map LinearMap.id (((LinearMap.mul ℂ R).flip g).comp (c f)) (δ u))
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_comp, TensorProduct.map_add_right, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_comp, TensorProduct.map_smul_right, LinearMap.smul_apply])

/-- Convolution acts on the tensor product using the adjoint coaction on the first factor. -/
def leftConvolution : R →ₗ[ℂ] E where
  toFun f := TensorProduct.lift (convolutionBilinear δ c f)
  map_add' f g := by
    apply TensorProduct.ext'
    intro u h
    change TensorProduct.map LinearMap.id (((LinearMap.mul ℂ R).flip h).comp (c (f + g))) (δ u) =
      TensorProduct.map LinearMap.id (((LinearMap.mul ℂ R).flip h).comp (c f)) (δ u) +
      TensorProduct.map LinearMap.id (((LinearMap.mul ℂ R).flip h).comp (c g)) (δ u)
    simp only [map_add, LinearMap.comp_add, TensorProduct.map_add_right, LinearMap.add_apply]
  map_smul' a f := by
    apply TensorProduct.ext'
    intro u h
    change TensorProduct.map LinearMap.id (((LinearMap.mul ℂ R).flip h).comp (c (a • f))) (δ u) =
      a • TensorProduct.map LinearMap.id (((LinearMap.mul ℂ R).flip h).comp (c f)) (δ u)
    simp only [map_smul, LinearMap.comp_smul, TensorProduct.map_smul_right, LinearMap.smul_apply]

theorem leftConvolution_tmul (f g : R) (u : U) :
    leftConvolution δ c f (u ⊗ₜ[ℂ] g) =
      TensorProduct.map LinearMap.id (((LinearMap.mul ℂ R).flip g).comp (c f)) (δ u) := rfl

/-- Coassociativity and multiplication of convolution functionals give an associative action. -/
theorem leftConvolution_mul
    (hδ : ∀ u, TensorProduct.assoc ℂ U C C (δ.toLinearMap.rTensor C (δ u)) =
      (Coalgebra.comul (R := ℂ)).lTensor U (δ u))
    (hc : ∀ f g a, c (f * g) a =
      LinearMap.mul' ℂ R (TensorProduct.map (c f) (c g) (Coalgebra.comul (R := ℂ) a)))
    (f g : R) :
    leftConvolution δ c (f * g) = leftConvolution δ c f * leftConvolution δ c g := by
  apply TensorProduct.ext'
  intro u h
  change leftConvolution δ c (f * g) (u ⊗ₜ[ℂ] h) =
    leftConvolution δ c f (leftConvolution δ c g (u ⊗ₜ[ℂ] h))
  let eval : U ⊗[ℂ] (C ⊗[ℂ] C) →ₗ[ℂ] T := TensorProduct.map LinearMap.id
    (((LinearMap.mul ℂ R).flip h).comp ((LinearMap.mul' ℂ R).comp (TensorProduct.map (c f) (c g))))
  calc
    _ = eval ((Coalgebra.comul (R := ℂ)).lTensor U (δ u)) := by
      rw [leftConvolution_tmul]
      generalize δ u = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t v ht hv => simp only [map_add, ht, hv]
      | tmul v a =>
        simp only [eval, LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.comp_apply, ← hc f g a]
    _ = eval (TensorProduct.assoc ℂ U C C (δ.toLinearMap.rTensor C (δ u))) := by rw [hδ u]
    _ = _ := by
      rw [leftConvolution_tmul δ c g]
      generalize δ u = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t v ht hv => simp only [map_add, ht, hv]
      | tmul v a =>
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.map_tmul,
          LinearMap.id_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply']
        rw [leftConvolution_tmul]
        generalize δ v = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
        | tmul w b =>
          simp only [eval, TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.mul'_apply, mul_assoc]

/-- The operator corresponding to moving a convolution functional past an enveloping operator. -/
def switchOperator (f : R) : U ⊗[ℂ] C →ₗ[ℂ] E :=
  TensorProduct.lift ((LinearMap.mul ℂ E).compl₁₂ leftEnveloping ((leftConvolution δ c).comp (c f)))

@[simp] theorem switchOperator_tmul (f : R) (u : U) (a : C) :
    switchOperator δ c f (u ⊗ₜ[ℂ] a) = leftEnveloping u * leftConvolution δ c (c f a) := rfl

/-- The relation between the two operators follows from multiplicativity of the coaction. -/
theorem leftConvolution_leftEnveloping
    (hc : ∀ f a b, c (c f a) b = c f (a * b)) (f : R) (u : U) :
    leftConvolution δ c f * leftEnveloping u = switchOperator δ c f (δ u) := by
  apply TensorProduct.ext'
  intro v g
  change leftConvolution δ c f (leftEnveloping u (v ⊗ₜ[ℂ] g)) =
    switchOperator δ c f (δ u) (v ⊗ₜ[ℂ] g)
  rw [leftEnveloping_tmul, leftConvolution_tmul, map_mul]
  generalize δ u = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]
  | tmul w a =>
    rw [switchOperator_tmul]
    change _ = leftEnveloping w (leftConvolution δ c (c f a) (v ⊗ₜ[ℂ] g))
    rw [leftConvolution_tmul]
    generalize δ v = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]
    | tmul t b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, leftEnveloping_tmul, hc f a b]

/-- The ordered product of two linear maps with values in an algebra. -/
def orderedProduct {A : Type*} [Ring A] [Algebra ℂ A]
    (a : U →ₗ[ℂ] A) (b : R →ₗ[ℂ] A) : T →ₗ[ℂ] A :=
  TensorProduct.lift ((LinearMap.mul ℂ A).compl₁₂ a b)

@[simp] theorem orderedProduct_tmul {A : Type*} [Ring A] [Algebra ℂ A]
    (a : U →ₗ[ℂ] A) (b : R →ₗ[ℂ] A) (u : U) (f : R) :
    orderedProduct a b (u ⊗ₜ[ℂ] f) = a u * b f := rfl

/-- The ordered product of two linear actions. -/
def ordered {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : U →ₗ[ℂ] Module.End ℂ V) (b : R →ₗ[ℂ] Module.End ℂ V) : T →ₗ[ℂ] Module.End ℂ V :=
  orderedProduct a b

@[simp] theorem ordered_tmul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : U →ₗ[ℂ] Module.End ℂ V) (b : R →ₗ[ℂ] Module.End ℂ V) (u : U) (f : R) :
    ordered a b (u ⊗ₜ[ℂ] f) = a u * b f := rfl

/-- The left regular ordered action. -/
abbrev tensorOperator : T →ₗ[ℂ] E := ordered leftEnveloping (leftConvolution δ c)

@[simp] theorem tensorOperator_tmul (u : U) (f : R) :
    tensorOperator δ c (u ⊗ₜ[ℂ] f) = leftEnveloping u * leftConvolution δ c f := rfl

theorem tensorOperator_tmul_apply (u v : U) (f g : R) (s : Finset (U × C))
    (hs : δ v = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) :
    tensorOperator δ c (u ⊗ₜ[ℂ] f) (v ⊗ₜ[ℂ] g) =
      ∑ i ∈ s, (u * i.1) ⊗ₜ[ℂ] (c f i.2 * g) := by
  rw [tensorOperator_tmul, Module.End.mul_apply, leftConvolution_tmul, hs]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', leftEnveloping_tmul]

/-- Multiplicative actions satisfying the change of order give an action of ordered tensors. -/
theorem orderedProduct_mul_apply_of_sum {A : Type*} [Ring A] [Algebra ℂ A]
    (a : U →ₗ[ℂ] A) (b : R →ₗ[ℂ] A)
    (ha : ∀ u v, a (u * v) = a u * a v) (hb : ∀ f g, b (f * g) = b f * b g)
    (hswitch : ∀ f v (s : Finset (U × C)), δ v = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2 →
      b f * a v = ∑ i ∈ s, a i.1 * b (c f i.2))
    (x y : T) :
    orderedProduct a b (tensorOperator δ c x y) = orderedProduct a b x * orderedProduct a b y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, add_mul, hx, hz]
  | tmul u f =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, mul_add, hy, hz]
    | tmul v g =>
      obtain ⟨s, hs⟩ := TensorProduct.exists_finset (δ v)
      have h := hswitch f v s hs
      calc
        _ = ∑ i ∈ s, (a u * (a i.1 * b (c f i.2))) * b g := by
          rw [tensorOperator_tmul_apply δ c _ _ _ _ s hs, map_sum]
          simp only [orderedProduct_tmul, ha, hb, mul_assoc]
        _ = (a u * (∑ i ∈ s, a i.1 * b (c f i.2))) * b g := by
          simp only [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by rw [← h]; simp only [orderedProduct_tmul, mul_assoc]

theorem orderedProduct_mul_apply {A : Type*} [Ring A] [Algebra ℂ A]
    (a : U →ₗ[ℂ] A) (b : R →ₗ[ℂ] A)
    (ha : ∀ u v, a (u * v) = a u * a v) (hb : ∀ f g, b (f * g) = b f * b g)
    (hswitch : ∀ f v,
      b f * a v = TensorProduct.lift ((LinearMap.mul ℂ _).compl₁₂ a (b.comp (c f))) (δ v))
    (x y : T) :
    orderedProduct a b (tensorOperator δ c x y) = orderedProduct a b x * orderedProduct a b y := by
  refine orderedProduct_mul_apply_of_sum δ c a b ha hb ?_ x y
  intro f v s hs
  rw [hswitch f v, hs, map_sum]
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.mul_apply']
theorem ordered_mul_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : U →ₗ[ℂ] Module.End ℂ V) (b : R →ₗ[ℂ] Module.End ℂ V)
    (ha : ∀ u v, a (u * v) = a u * a v) (hb : ∀ f g, b (f * g) = b f * b g)
    (hswitch : ∀ f v,
      b f * a v = TensorProduct.lift ((LinearMap.mul ℂ _).compl₁₂ a (b.comp (c f))) (δ v))
    (x y : T) :
    ordered a b (tensorOperator δ c x y) = ordered a b x * ordered a b y :=
  orderedProduct_mul_apply δ c a b ha hb hswitch x y

variable
  (hδ : ∀ u, TensorProduct.assoc ℂ U C C (δ.toLinearMap.rTensor C (δ u)) =
    (Coalgebra.comul (R := ℂ)).lTensor U (δ u))
  (hc : ∀ f g a, c (f * g) a =
    LinearMap.mul' ℂ R (TensorProduct.map (c f) (c g) (Coalgebra.comul (R := ℂ) a)))
  (hc' : ∀ f a b, c (c f a) b = c f (a * b))

include hδ hc hc' in
/-- The left regular ordered action realizes multiplication by composition. -/
theorem tensorOperator_mul_apply (x y : T) :
    tensorOperator δ c (tensorOperator δ c x y) = tensorOperator δ c x * tensorOperator δ c y :=
  ordered_mul_apply δ c leftEnveloping (leftConvolution δ c) leftEnveloping_mul
    (leftConvolution_mul δ c hδ hc) (leftConvolution_leftEnveloping δ c hc') x y

/-- The ordered operators form a nonunital subalgebra of the endomorphism algebra. -/
def operatorAlgebra : NonUnitalSubalgebra ℂ E where
  toSubmodule := LinearMap.range (tensorOperator δ c)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨tensorOperator δ c x y, tensorOperator_mul_apply δ c hδ hc hc' x y⟩

end ClassicalFPP.HeckeOperators

