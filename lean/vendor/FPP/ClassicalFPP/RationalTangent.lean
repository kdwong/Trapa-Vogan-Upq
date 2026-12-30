import ClassicalFPP.RationalTensorMaps
import Mathlib.Tactic.NoncommRing

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP

variable {B : Type*} [CommRing B] [Bialgebra ℂ B]

/-- The first-order product identity at the identity of the group. -/
theorem tangentFunctional_mul (D : AlgebraicGroupLieAlgebra ℂ B) (b c : B) :
    tangentFunctional B D (b * c) =
      tangentFunctional B D b * Coalgebra.counit c +
        Coalgebra.counit b * tangentFunctional B D c := by
  change Coalgebra.counit (D.val (b * c)) =
    Coalgebra.counit (D.val b) * Coalgebra.counit c +
      Coalgebra.counit b * Coalgebra.counit (D.val c)
  rw [D.val.leibniz]
  simp only [smul_eq_mul, map_add, ← Bialgebra.counitAlgHom_apply, map_mul]
  ring

namespace RationalComodule

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem counit_component [TauCeti.Comodule ℂ B V] (v : V) :
    LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (coact (C := B) v) = v := by
  rw [LinearMap.tensorComponent_def, LinearMap.comp_apply, lTensor_counit_coact]
  change (1 : ℂ) • v = v
  exact one_smul ℂ v

/-- Equivariant linear maps intertwine the differentiated actions. -/
theorem differential_natural [TauCeti.Comodule ℂ B V] [TauCeti.Comodule ℂ B W]
    (D : AlgebraicGroupLieAlgebra ℂ B) (f : Hom ℂ B V W) (v : V) :
    coactComponent (tangentFunctional B D) (f v) =
      f (coactComponent (tangentFunctional B D) v) := by
  rw [coactComponent_apply, coactComponent_apply, ← f.map_coact_apply,
    LinearMap.tensorComponent_map, LinearMap.comp_id]
  rfl

private theorem tangent_combine (D : AlgebraicGroupLieAlgebra ℂ B)
    (x : V ⊗[ℂ] B) (y : W ⊗[ℂ] B) :
    LinearMap.tensorComponent (tangentFunctional B D) (tensorCombine (x ⊗ₜ[ℂ] y)) =
      LinearMap.tensorComponent (tangentFunctional B D) x ⊗ₜ[ℂ]
        LinearMap.tensorComponent Coalgebra.counit y +
      LinearMap.tensorComponent Coalgebra.counit x ⊗ₜ[ℂ]
        LinearMap.tensorComponent (tangentFunctional B D) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz =>
    simp only [TensorProduct.add_tmul, map_add, hx, hz]
    abel
  | tmul v b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, map_add, hy, hz]
      abel
    | tmul w c =>
      simp only [tensorCombine_tmul_tmul, LinearMap.tensorComponent_tmul, tangentFunctional_mul,
        TensorProduct.smul_tmul_smul, add_smul]

/-- Differentiation of the tensor action obeys the product rule. -/
theorem differential_tensor [TauCeti.Comodule ℂ B V] [TauCeti.Comodule ℂ B W]
    (D : AlgebraicGroupLieAlgebra ℂ B) (v : V) (w : W) :
    letI := tensor ℂ B V W
    coactComponent (tangentFunctional B D) (v ⊗ₜ[ℂ] w) =
      coactComponent (tangentFunctional B D) v ⊗ₜ[ℂ] w +
      v ⊗ₜ[ℂ] coactComponent (tangentFunctional B D) w := by
  let _ := tensor ℂ B V W
  simp only [coactComponent_apply, tensor_coact, tensorCoact_tmul,
    tangent_combine, counit_component]

/-- The differentiated tensor component satisfies the product rule at the counit. -/
theorem tangent_component_mul {A : Type*} [Ring A] [Algebra ℂ A] (D : AlgebraicGroupLieAlgebra ℂ B) (x y : A ⊗[ℂ] B) :
    LinearMap.tensorComponent (tangentFunctional B D) (x * y) =
      LinearMap.tensorComponent (tangentFunctional B D) x * LinearMap.tensorComponent Coalgebra.counit y +
      LinearMap.tensorComponent Coalgebra.counit x * LinearMap.tensorComponent (tangentFunctional B D) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz =>
    simp only [add_mul, map_add, hx, hz]
    abel
  | tmul u b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz =>
      simp only [mul_add, map_add, hy, hz]
      abel
    | tmul w c =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.tensorComponent_tmul,
        tangentFunctional_mul, add_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (Coalgebra.counit c), mul_comm (tangentFunctional B D c)]

end RationalComodule

namespace EnvelopingCoaction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  (d : TauCeti.Comodule ℂ B g) (hd : PreservesBracket d)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ



/-- On the enveloping algebra the differentiated adjoint action is
the inner derivation determined by its action on Lie generators. -/
theorem differential_adjoint (D : AlgebraicGroupLieAlgebra ℂ B) (a : g)
    (h : letI := d; ∀ x : g, coactComponent (tangentFunctional B D) x = ⁅a, x⁆) (u : U) :
    letI := comodule d hd
    coactComponent (tangentFunctional B D) u = ι a * u - u * ι a := by
  let _ := comodule d hd
  let _ := d
  let F := algebraMap d hd
  let δ := coactComponent (R := ℂ) (C := B) (M := U) (tangentFunctional B D)
  have hmul (x y : U) : δ (x * y) = δ x * y + x * δ y := by
    change LinearMap.tensorComponent (tangentFunctional B D) (F (x * y)) = _
    rw [map_mul, RationalComodule.tangent_component_mul]
    change δ x * LinearMap.tensorComponent Coalgebra.counit (coact (C := B) y) +
      LinearMap.tensorComponent Coalgebra.counit (coact (C := B) x) * δ y = _
    rw [RationalComodule.counit_component, RationalComodule.counit_component]
  change δ u = _
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    let i := (ι : g →ₗ⁅ℂ⁆ U).toLinearMap
    change LinearMap.tensorComponent (tangentFunctional B D) (F (ι x)) = _
    rw [algebraMap_ι]
    change LinearMap.tensorComponent (tangentFunctional B D)
      (TensorProduct.map i LinearMap.id (d.coact x)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
    change ι (coactComponent (tangentFunctional B D) x) = _
    rw [h, LieHom.map_lie, Ring.lie_def]
  | algebraMap z =>
    change LinearMap.tensorComponent (tangentFunctional B D) (F (Algebra.algebraMap ℂ U z)) = _
    rw [F.commutes, Algebra.TensorProduct.algebraMap_apply,
      LinearMap.tensorComponent_tmul]
    have h₁ : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (D.val 1) = 0
      simp
    rw [h₁, zero_smul, (Algebra.commutes z (ι a)), sub_self]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]; abel
  | mul x y hx hy => rw [hmul, hx, hy]; noncomm_ring

end EnvelopingCoaction
end ClassicalFPP
