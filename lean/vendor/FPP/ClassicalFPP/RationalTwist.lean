import SharedGK.Modules.Basic
import ClassicalFPP.RationalTangent
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {B X V : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]

/-- Multiplication of the coefficients by a fixed element. -/
abbrev shift (V : Type*) [AddCommGroup V] [Module ℂ V] (c : B) :
    V ⊗[ℂ] B →ₗ[ℂ] V ⊗[ℂ] B :=
  ((LinearMap.mul ℂ B).flip c).lTensor V

variable [TauCeti.Comodule ℂ B V]

/-- Tensoring with a character on the same underlying vector space. -/
@[instance_reducible] def twist (c : GroupLike ℂ B) : TauCeti.Comodule ℂ B V where
  coact := (shift V (c : B)).comp (coact (C := B))
  coassoc := by
    let m := (LinearMap.mul ℂ B).flip (c : B)
    let δ := coact (R := ℂ) (C := B) (M := V)
    let a := TensorProduct.assoc ℂ V B B
    let f := TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) (TensorProduct.map m m)
    have h₁ : a.toLinearMap.comp ((((m.lTensor V).comp δ).rTensor B).comp (m.lTensor V)) =
        f.comp (a.toLinearMap.comp (δ.rTensor B)) := by
      apply TensorProduct.ext'
      intro v b
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe]
      generalize δ v = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
      | tmul v d => simp [a, f]
    have h₂ : (Coalgebra.comul (R := ℂ)).lTensor V ∘ₗ m.lTensor V =
        f.comp ((Coalgebra.comul (R := ℂ)).lTensor V) := by
      apply TensorProduct.ext'
      intro v b
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, f, TensorProduct.map_tmul,
        LinearMap.id_apply]
      congr 1
      change Coalgebra.comul (b * (c : B)) = TensorProduct.map m m (Coalgebra.comul b)
      rw [← Bialgebra.comulAlgHom_apply, map_mul, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, c.isGroupLikeElem_val.comul_eq_tmul_self]
      generalize Coalgebra.comul (R := ℂ) b = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [add_mul, map_add, hz, hw]
      | tmul b d => simp [m, Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
    apply LinearMap.ext
    intro v
    change a (((m.lTensor V).comp δ).rTensor B (m.lTensor V (δ v))) =
      (Coalgebra.comul (R := ℂ)).lTensor V (m.lTensor V (δ v))
    rw [show a (((m.lTensor V).comp δ).rTensor B (m.lTensor V (δ v))) =
      f (a (δ.rTensor B (δ v))) from LinearMap.congr_fun h₁ (δ v),
      show (Coalgebra.comul (R := ℂ)).lTensor V (m.lTensor V (δ v)) =
        f ((Coalgebra.comul (R := ℂ)).lTensor V (δ v)) from LinearMap.congr_fun h₂ (δ v),
      coassoc_apply]
  lTensor_counit_comp_coact := by
    let m := (LinearMap.mul ℂ B).flip (c : B)
    have h : (Coalgebra.counit (R := ℂ)).comp m = Coalgebra.counit := by
      ext b
      change Coalgebra.counit (b * (c : B)) = Coalgebra.counit b
      rw [← Bialgebra.counitAlgHom_apply, map_mul, Bialgebra.counitAlgHom_apply,
        Bialgebra.counitAlgHom_apply, c.isGroupLikeElem_val.counit_eq_one, mul_one]
    change (Coalgebra.counit (R := ℂ)).lTensor V ∘ₗ m.lTensor V ∘ₗ
      coact (C := B) = _
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, h, TauCeti.Comodule.lTensor_counit_comp_coact]

theorem differential_twist (c : GroupLike ℂ B) (D : AlgebraicGroupLieAlgebra ℂ B) (v : V) :
    LinearMap.tensorComponent (tangentFunctional B D) ((twist (V := V) c).coact v) =
      coactComponent (tangentFunctional B D) v + tangentFunctional B D (c : B) • v := by
  let t := tangentFunctional B D
  let e : B →ₗ[ℂ] ℂ := Coalgebra.counit
  have h (z : V ⊗[ℂ] B) : LinearMap.tensorComponent t (shift V (c : B) z) =
      LinearMap.tensorComponent t z + t (c : B) • LinearMap.tensorComponent e z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw =>
      simp only [map_add, hz, hw, smul_add]
      abel
    | tmul v b =>
      simp [shift, LinearMap.lTensor_tmul, LinearMap.tensorComponent_tmul, t,
        tangentFunctional_mul, c.isGroupLikeElem_val.counit_eq_one, e, add_smul, smul_smul, mul_comm]
  change LinearMap.tensorComponent t (shift V (c : B) (coact (C := B) v)) = _
  rw [h, counit_component, coactComponent_apply]

omit [TauCeti.Comodule ℂ B V] in
theorem combine_shift (c : B) (x : X ⊗[ℂ] B) (z : V ⊗[ℂ] B) :
    tensorCombine (x ⊗ₜ[ℂ] shift V c z) =
      shift (X ⊗[ℂ] V) c (tensorCombine (x ⊗ₜ[ℂ] z)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul x b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | tmul v d => simp [shift, LinearMap.lTensor_tmul, mul_left_comm]

end ClassicalFPP.RationalComodule

