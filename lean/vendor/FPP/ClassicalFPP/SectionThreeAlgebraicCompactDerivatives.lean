import ClassicalFPP.CompactAlgebraicCoordinateFunctional
import ClassicalFPP.CompactContragredient
import ClassicalFPP.InvariantCoefficientDifferentials
import ClassicalFPP.RegularHomTranslation
import ClassicalFPP.SeparatingPointRestriction

noncomputable section

open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.RationalComodule

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

local notation "B⋆" => WithConv (B →ₗ[ℂ] ℂ)
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)
local notation "reg" => TauCeti.Comodule.instSelf (R := ℂ) (C := B)

private theorem convolution_apply_right_point
    (Λ : B →ₗ[ℂ] ℂ) (p : Points) (a : B) :
    (toConv Λ * toConv p.ofConv.toLinearMap : B⋆) a =
      Λ (atPoint p.ofConv (reg) a) := by
  rw [LinearMap.convMul_apply]
  change _ = Λ (LinearMap.tensorComponent p.ofConv.toLinearMap (Coalgebra.comul a))
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [LinearMap.tensorComponent_tmul, mul_comm]

/-- The normalized coordinate functional, fixed by the right action of a
separating family of compact points, is invariant under both
convolution actions. -/
theorem compactCoordinateFunctional_convolution
    {K : Type*} (p : K → Points)
    (hsep : SeparatingPointFamily (fun k ↦ (p k).ofConv))
    (Λ : B →ₗ[ℂ] ℂ) (h₁ : Λ 1 = 1)
    (hΛ : ∀ k a, Λ (atPoint (p k).ofConv (reg) a) = Λ a) :
    CompactHecke.IsLeftIntegral (toConv Λ) ∧ CompactHecke.IsRightIntegral (toConv Λ) := by
  let f : B⋆ := toConv Λ
  have htr (a : B) : CompactHecke.translate f a = Λ a • (1 : B) := by
    apply hsep
    intro k
    change (toConv (p k).ofConv.toLinearMap : B⋆) (CompactHecke.translate f a) =
      (p k).ofConv (Λ a • (1 : B))
    rw [CompactHecke.eval_translate, convolution_apply_right_point, hΛ, map_smul, map_one, smul_eq_mul, mul_one]
  have hright : CompactHecke.IsRightIntegral f := by
    intro g
    apply WithConv.ext
    ext a
    change (f * g) a = g 1 • f a
    rw [← CompactHecke.eval_translate, htr]
    change g.ofConv (Λ a • (1 : B)) = _
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  let S := CompactHecke.convolutionAntipode (C := B)
  have hS₁ (g : B⋆) : S g 1 = g 1 := by
    simp [S, HopfAlgebra.antipode_one]
  have hSS (g : B⋆) : S (S g) = g := by
    apply WithConv.ext
    ext a
    change g (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a)) = g a
    exact congrArg (fun x : B ↦ g x)
      (congrArg (fun t : WithConv (B →ₐ[ℂ] B) ↦ t.ofConv a)
        (inv_inv (toConv (AlgHom.id ℂ B))))
  have hSmul (z : ℂ) (g : B⋆) : S (z • g) = z • S g := by
    apply WithConv.ext
    ext a
    rfl
  have hleft : CompactHecke.IsLeftIntegral (S f) := by
    intro g
    calc
      g * S f = S (f * S g) := by
        rw [show S (f * S g) = S (S g) * S f from CompactHecke.convolutionAntipode_mul _ _, hSS]
      _ = g 1 • S f := by rw [hright, hSmul, hS₁]
  have hS : S f = f := by
    have h := hleft f
    rw [show f 1 = 1 from h₁, one_smul] at h
    rw [← h, hright, hS₁, show f 1 = 1 from h₁, one_smul]
  refine ⟨?_, hright⟩
  change CompactHecke.IsLeftIntegral f
  rwa [hS] at hleft

/-- Differentiation of the first factor of multiplication on the
coordinate algebra. -/
def compactLeftDifferential (D : AlgebraicGroupLieAlgebra ℂ B) : B →ₗ[ℂ] B :=
  CompactHecke.translate (toConv (tangentFunctional B D))

private theorem translate_eq_component (f : B⋆) (a : B) :
    CompactHecke.translate f a =
      LinearMap.tensorComponent f.ofConv (TensorProduct.comm ℂ B B (Coalgebra.comul a)) := by
  change TensorProduct.lid ℂ B (f.ofConv.rTensor B (Coalgebra.comul a)) = _
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [LinearMap.tensorComponent_tmul]

/-- The compact derivative satisfies Leibniz's identity. -/
theorem compactLeftDifferential_mul (hB : AlgebraicPointsSeparate B)
    (D : AlgebraicGroupLieAlgebra ℂ B) (a b : B) :
    compactLeftDifferential D (a * b) =
      compactLeftDifferential D a * b + a * compactLeftDifferential D b := by
  let Δ := (Algebra.TensorProduct.comm ℂ B B).toAlgHom.comp (Bialgebra.comulAlgHom ℂ B)
  have hε (x : B) : LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (Δ x) = x := by
    rw [← show CompactHecke.translate (1 : B⋆) x =
      LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (Δ x) from
        translate_eq_component 1 x]
    apply hB
    intro p
    change (toConv p.toLinearMap : B⋆) (CompactHecke.translate 1 x) = _
    rw [CompactHecke.eval_translate, one_mul]
    rfl
  have hD (x : B) :
      compactLeftDifferential D x = LinearMap.tensorComponent (tangentFunctional B D) (Δ x) :=
    translate_eq_component _ x
  rw [hD, map_mul, tangent_component_mul, hε, hε, ← hD, ← hD]

/-- An invariant functional vanishes on a derivative of an algebraic
compact coefficient. -/
theorem compactLeftDifferential_functional_zero (Λ : B →ₗ[ℂ] ℂ)
    (hΛ : CompactHecke.IsLeftIntegral (toConv Λ))
    (D : AlgebraicGroupLieAlgebra ℂ B) (a : B) :
    Λ (compactLeftDifferential D a) = 0 := by
  let f : B⋆ := toConv (tangentFunctional B D)
  change (toConv Λ : B⋆) (CompactHecke.translate f a) = 0
  rw [CompactHecke.eval_translate, hΛ]
  have h : f 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  rw [h, zero_smul]
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A left derivative differentiates the functional in a matrix
coefficient. -/
theorem compactLeftDifferential_matrixCoefficient (c : TauCeti.Comodule ℂ B V)
    (D : AlgebraicGroupLieAlgebra ℂ B) (φ : Module.Dual ℂ V) (v : V) :
    letI := c
    compactLeftDifferential D (matrixCoefficient (C := B) φ v) =
      matrixCoefficient (C := B) (φ.comp (lieAction V D)) v := by
  letI := c
  rw [compactLeftDifferential, translate_eq_component, comul_matrixCoefficient]
  have hφ (u : V) : tangentFunctional B D (matrixCoefficient (C := B) φ u) =
      φ (lieAction V D u) := by
    rw [matrixCoefficient_def, lieAction_apply, coactComponent_apply]
    generalize c.coact u = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a => simp [LinearMap.tensorComponent_tmul, mul_comm]
  rw [matrixCoefficient_def]
  generalize c.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a => simp [LinearMap.tensorComponent_tmul, hφ]

end ClassicalFPP.RationalComodule
