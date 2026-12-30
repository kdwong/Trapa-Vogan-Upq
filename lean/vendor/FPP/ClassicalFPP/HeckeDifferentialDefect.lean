import ClassicalFPP.FullHecke
import ClassicalFPP.PointTangentConjugation
import Mathlib.Tactic.Abel

noncomputable section

open WithConv TauCeti.Comodule
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.FullHecke

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C g : Type*} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "envCoact" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "m" => product (envCoact)
local notation "epsC" => Coalgebra.counit (R := ℂ)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem coefficient_convOne (a : C) :
    coefficient (1 : C⋆) a = epsC a • (1 : C⋆) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  change epsC (a * b) = epsC a * epsC b
  exact Bialgebra.counit_mul a b

private theorem coefficient_tangent (D : AlgebraicGroupLieAlgebra ℂ C) (a : C) :
    coefficient (toConv (tangentFunctional C D)) a =
      tangentFunctional C D a • (1 : C⋆) + epsC a • toConv (tangentFunctional C D) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  exact tangentFunctional_mul D a b

theorem product_left_enveloping_tmul (u v : U) (f : C⋆) :
    m (u ⊗ₜ[ℂ] (1 : C⋆)) (v ⊗ₜ[ℂ] f) = (u * v) ⊗ₜ[ℂ] f := by
  let _ := EnvelopingCoaction.comodule P.adjoint hP
  have he : LinearMap.tensorComponent epsC (envCoact v) = v :=
    RationalComodule.counit_component (B := C) v
  have h (z : U ⊗[ℂ] C) :
      TensorProduct.map LinearMap.id
        (((LinearMap.mul ℂ C⋆).flip f).comp (coefficient (1 : C⋆))) z =
        LinearMap.tensorComponent epsC z ⊗ₜ[ℂ] f := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul w a =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        coefficient_convOne, LinearMap.flip_apply, LinearMap.mul_apply', smul_mul_assoc, one_mul,
        LinearMap.tensorComponent_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  rw [HeckeOperators.tensorOperator_tmul, Module.End.mul_apply, HeckeOperators.leftConvolution_tmul,
    h, he, HeckeOperators.leftEnveloping_tmul]

private theorem product_tangent_enveloping (D : AlgebraicGroupLieAlgebra ℂ C) (u : U)
    (hD : letI := P.adjoint
      ∀ x : g, coactComponent (tangentFunctional C D) x = ⁅P.inclusion D, x⁆) :
    m ((1 : U) ⊗ₜ[ℂ] toConv (tangentFunctional C D)) (u ⊗ₜ[ℂ] (1 : C⋆)) =
      (ι (P.inclusion D) * u - u * ι (P.inclusion D)) ⊗ₜ[ℂ] (1 : C⋆) +
        u ⊗ₜ[ℂ] toConv (tangentFunctional C D) := by
  let _ := EnvelopingCoaction.comodule P.adjoint hP
  let t := tangentFunctional C D
  have hepsC : LinearMap.tensorComponent epsC (envCoact u) = u :=
    RationalComodule.counit_component (B := C) u
  have ht : LinearMap.tensorComponent t (envCoact u) =
      ι (P.inclusion D) * u - u * ι (P.inclusion D) :=
    EnvelopingCoaction.differential_adjoint P.adjoint hP D (P.inclusion D) hD u
  have h (z : U ⊗[ℂ] C) :
      TensorProduct.map LinearMap.id (coefficient (toConv t)) z =
        LinearMap.tensorComponent t z ⊗ₜ[ℂ] (1 : C⋆) +
        LinearMap.tensorComponent epsC z ⊗ₜ[ℂ] toConv t := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, hx, hy]
      abel
    | tmul w a =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, coefficient_tangent,
        LinearMap.tensorComponent_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, t]
  rw [product_right_enveloping, HeckeOperators.rightEnveloping_tmul,
    show LinearMap.mul ℂ U 1 = LinearMap.id from LinearMap.ext one_mul]
  exact (h (envCoact u)).trans (by rw [ht, hepsC])

/-- The difference of the two compact differential operators commutes with the
ambient enveloping algebra in the full convolution realization. -/
theorem differentialDefect_commutes_enveloping (D : AlgebraicGroupLieAlgebra ℂ C)
    (hD : letI := P.adjoint
      ∀ x : g, coactComponent (tangentFunctional C D) x = ⁅P.inclusion D, x⁆) (u : U) :
    let z := (ι (P.inclusion D)) ⊗ₜ[ℂ] (1 : C⋆) -
      (1 : U) ⊗ₜ[ℂ] toConv (tangentFunctional C D)
    m z (u ⊗ₜ[ℂ] (1 : C⋆)) = m (u ⊗ₜ[ℂ] (1 : C⋆)) z := by
  dsimp only
  simp only [map_sub, LinearMap.sub_apply, product_left_enveloping_tmul,
    product_tangent_enveloping P hP D u hD, TensorProduct.sub_tmul, mul_one]
  abel

open RationalComodule

/-- Left multiplication by an algebraic point applies the point action to
the enveloping factor and convolves the compact factor. -/
theorem product_left_point_tmul (p : C →ₐ[ℂ] ℂ) (u : U) (f : C⋆) :
    m ((1 : U) ⊗ₜ[ℂ] toConv p.toLinearMap) (u ⊗ₜ[ℂ] f) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) u ⊗ₜ[ℂ] (toConv p.toLinearMap * f) := by
  let α : C⋆ := toConv p.toLinearMap
  have hα (a : C) : coefficient α a = p a • α := by
    apply WithConv.ext
    apply LinearMap.ext
    intro b
    exact p.map_mul a b
  have h (z : U ⊗[ℂ] C) :
      TensorProduct.map LinearMap.id (((LinearMap.mul ℂ C⋆).flip f).comp (coefficient α)) z =
        LinearMap.tensorComponent p.toLinearMap z ⊗ₜ[ℂ] (α * f) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul w a =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, hα,
        LinearMap.flip_apply, LinearMap.mul_apply', smul_mul_assoc, LinearMap.tensorComponent_tmul,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, AlgHom.toLinearMap_apply]
  rw [HeckeOperators.tensorOperator_tmul, Module.End.mul_apply, HeckeOperators.leftConvolution_tmul,
    h, HeckeOperators.leftEnveloping_tmul, one_mul]
  rfl

/-- Point covariance of the compact differential relation from covariance of the inclusion. -/
theorem differentialDefect_covariant_atPoint_of_inclusion (p : WithConv (C →ₐ[ℂ] ℂ))
    (D : AlgebraicGroupLieAlgebra ℂ C)
    (hconj : atPoint p.ofConv P.adjoint (P.inclusion D) =
      P.inclusion (conjugateTangent p D)) :
    let α : C⋆ := toConv p.ofConv.toLinearMap
    let z (E : AlgebraicGroupLieAlgebra ℂ C) := ι (P.inclusion E) ⊗ₜ[ℂ] (1 : C⋆) -
      (1 : U) ⊗ₜ[ℂ] toConv (tangentFunctional C E)
    m ((1 : U) ⊗ₜ[ℂ] α) (z D) =
      m (z (conjugateTangent p D)) ((1 : U) ⊗ₜ[ℂ] α) := by
  let d := EnvelopingCoaction.comodule P.adjoint hP
  let _ := d
  let _ := P.adjoint
  let j := EnvelopingCoaction.generatorHom P.adjoint hP
  have hi : atPoint p.ofConv d (ι (P.inclusion D)) = ι (P.inclusion (conjugateTangent p D)) :=
    (atPoint_natural p.ofConv j.toLinearMap j.map_coact (P.inclusion D)).trans
      (congrArg (ι : g →ₗ⁅ℂ⁆ U) hconj)
  have h₁ : atPoint p.ofConv d (1 : U) = 1 := by
    change LinearMap.tensorComponent p.ofConv.toLinearMap (envCoact 1) = _
    rw [map_one, Algebra.TensorProduct.one_def, LinearMap.tensorComponent_tmul,
      AlgHom.toLinearMap_apply, map_one, one_smul]
  have hmul : (toConv p.ofConv.toLinearMap : C⋆) * toConv (tangentFunctional C D) =
      toConv (tangentFunctional C (conjugateTangent p D)) * toConv p.ofConv.toLinearMap := by
    rw [tangentFunctional_conjugateTangent, mul_assoc (toConv p.ofConv.toLinearMap * _),
      ← AlgHom.toLinearMap_convMul, inv_mul_cancel, AlgHom.toLinearMap_convOne, mul_one]
  dsimp only
  simp only [map_sub, LinearMap.sub_apply, product_left_point_tmul P hP, hi, h₁, hmul,
    product_right_compact, LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.mul_apply',
    one_mul, mul_one]

variable [FiniteDimensional ℂ g]

/-- In the centerless case the differentiated adjoint action gives point covariance. -/
theorem differentialDefect_covariant_atPoint (p : WithConv (C →ₐ[ℂ] ℂ))
    (D : AlgebraicGroupLieAlgebra ℂ C)
    (hD : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : g),
        coactComponent (tangentFunctional C D) x = ⁅P.inclusion D, x⁆)
    (hcenter : LieAlgebra.center ℂ g = ⊥) :
    let α : C⋆ := toConv p.ofConv.toLinearMap
    let z (E : AlgebraicGroupLieAlgebra ℂ C) := ι (P.inclusion E) ⊗ₜ[ℂ] (1 : C⋆) -
      (1 : U) ⊗ₜ[ℂ] toConv (tangentFunctional C E)
    m ((1 : U) ⊗ₜ[ℂ] α) (z D) =
      m (z (conjugateTangent p D)) ((1 : U) ⊗ₜ[ℂ] α) :=
  differentialDefect_covariant_atPoint_of_inclusion P hP p D
    (P.inclusion_conjugateTangent hP hD hcenter p D)

end ClassicalFPP.FullHecke
