import ClassicalFPP.HeckeOperators

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.HeckeOperators

variable {C U R : Type*} [CommRing C] [Bialgebra ℂ C]
  [Ring U] [Algebra ℂ U] [NonUnitalRing R] [Module ℂ R]
  (δ : U →ₐ[ℂ] U ⊗[ℂ] C) (c : R →ₗ[ℂ] C →ₗ[ℂ] R)

local notation "T" => U ⊗[ℂ] R

/-- Right multiplication by an enveloping element, using its adjoint coaction. -/
def rightEnveloping (u : U) : Module.End ℂ T :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun v f ↦ TensorProduct.map (LinearMap.mul ℂ U v) (c f) (δ u))
    (fun _ _ _ ↦ by simp only [map_add, TensorProduct.map_add_left, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, TensorProduct.map_smul_left, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add, TensorProduct.map_add_right, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, TensorProduct.map_smul_right, LinearMap.smul_apply])

@[simp] theorem rightEnveloping_tmul (u v : U) (f : R) :
    rightEnveloping δ c u (v ⊗ₜ[ℂ] f) =
      TensorProduct.map (LinearMap.mul ℂ U v) (c f) (δ u) := rfl

/-- Right enveloping multiplication is linear in the enveloping element. -/
def rightEnvelopingLinear : U →ₗ[ℂ] Module.End ℂ T where
  toFun := rightEnveloping δ c
  map_add' u v := TensorProduct.ext' fun w f ↦ by
    simp only [LinearMap.add_apply, rightEnveloping_tmul, map_add]
  map_smul' a u := TensorProduct.ext' fun w f ↦ by
    simp only [LinearMap.smul_apply, rightEnveloping_tmul, map_smul, RingHom.id_apply]

theorem rightEnveloping_mul (hc : ∀ f a b, c (c f a) b = c f (a * b)) (u v : U) :
    rightEnveloping δ c (u * v) = rightEnveloping δ c v * rightEnveloping δ c u := by
  apply TensorProduct.ext'
  intro w f
  change rightEnveloping δ c (u * v) (w ⊗ₜ[ℂ] f) =
    rightEnveloping δ c v (rightEnveloping δ c u (w ⊗ₜ[ℂ] f))
  rw [rightEnveloping_tmul, map_mul, rightEnveloping_tmul]
  generalize δ u = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul t a =>
    simp only [TensorProduct.map_tmul, LinearMap.mul_apply', rightEnveloping_tmul]
    generalize δ v = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul z b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.mul_apply',
        hc, mul_assoc]

variable [SMulCommClass ℂ R R] [IsScalarTower ℂ R R]

/-- Multiplication on the right by an ordered pure tensor is right
enveloping multiplication followed by right convolution. -/
theorem tensorOperator_apply_right (x : T) (u : U) (f : R) :
    tensorOperator δ c x (u ⊗ₜ[ℂ] f) =
      ((LinearMap.mul ℂ R).flip f).lTensor U (rightEnveloping δ c u x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul v g =>
    rw [tensorOperator_tmul, Module.End.mul_apply, leftConvolution_tmul, rightEnveloping_tmul]
    generalize δ u = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w a => rfl

omit [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] in
theorem rightEnveloping_one (hc : ∀ (f : R), c f 1 = f) :
    rightEnveloping δ c 1 = LinearMap.id := by
  apply TensorProduct.ext'
  intro v f
  rw [rightEnveloping_tmul, map_one, Algebra.TensorProduct.one_def]
  simp only [TensorProduct.map_tmul, hc, LinearMap.mul_apply', mul_one, LinearMap.id_apply]

end ClassicalFPP.HeckeOperators

