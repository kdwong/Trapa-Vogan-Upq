import ClassicalFPP.RationalRestrictedDual

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule WithConv

namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ B V) (hB : AlgebraicPointsSeparate B)

local notation "Vdual" => Module.Dual ℂ V
local notation "Rdual" => RestrictedDual c hB
local notation "ev" => restrictedDualEvaluation c hB
local notation "Cofree" => cofree (B := B) (H := Vdual)
local notation "ε" => cofreeCounit (B := B) (H := Vdual)
local notation "S" => HopfAlgebra.antipode ℂ (A := B)

private theorem restrictedDual_tensor (t : Rdual) (v : V) :
    (Module.Dual.eval ℂ V v).rTensor B (t : Vdual ⊗[ℂ] B) =
      TensorProduct.map (ev t) S (c.coact v) := by
  apply tensor_eq_of_algebraicPoints hB
  intro p
  rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id,
    LinearMap.tensorComponent_map]
  let q : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  have e := (mem_restrictedDualSubspace c _).mp t.property q v
  exact e

/-- Contragredient duality for a rational functional holds for every coalgebra
functional, including tangent functionals at the identity. -/
theorem restrictedDual_component (l : B →ₗ[ℂ] ℂ) (t : Rdual) (v : V) :
    LinearMap.tensorComponent l (t : Vdual ⊗[ℂ] B) v =
      ev t (LinearMap.tensorComponent (l.comp S) (c.coact v)) := by
  have e := congrArg (LinearMap.tensorComponent l) (restrictedDual_tensor c hB t v)
  rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id,
    LinearMap.tensorComponent_map] at e
  exact e

/-- Taking a coefficient of the cofree coaction and applying the counit
returns the corresponding coefficient of the original tensor. -/
theorem cofreeCounit_tensorComponent {H : Type*} [AddCommGroup H] [Module ℂ H]
    (l : B →ₗ[ℂ] ℂ) (t : H ⊗[ℂ] B) :
    cofreeCounit (LinearMap.tensorComponent l ((cofree (B := B) (H := H)).coact t)) =
      LinearMap.tensorComponent l t := by
  have h := LinearMap.tensorComponent_map l (cofreeCounit (B := B) (H := H))
    (LinearMap.id : B →ₗ[ℂ] B) ((cofree (B := B) (H := H)).coact t)
  rw [LinearMap.comp_id] at h
  change LinearMap.tensorComponent l
    ((cofreeCounit (B := B) (H := H)).rTensor B ((cofree (B := B) (H := H)).coact t)) = _ at h
  rw [cofreeCounit_coact] at h
  exact h.symm

/-- The differentiated action on the rational dual is the negative transpose of
the original differentiated action. -/
theorem restrictedDual_differential (D : AlgebraicGroupLieAlgebra ℂ B) (t : Rdual) (v : V) :
    letI := restrictedDualCoaction c hB
    ev (coactComponent (tangentFunctional B D) t) v =
      -ev t (LinearMap.tensorComponent (tangentFunctional B D) (c.coact v)) := by
  let _ := Cofree
  let C := restrictedDualSubcomodule c hB
  let _ := restrictedDualCoaction c hB
  let l := tangentFunctional B D
  have e := RationalComodule.differential_natural D C.subtype t
  change LinearMap.tensorComponent l ((Cofree).coact (t : Vdual ⊗[ℂ] B)) =
    ((coactComponent l t : Rdual) : Vdual ⊗[ℂ] B) at e
  change ε ((coactComponent l t : Rdual) : Vdual ⊗[ℂ] B) v = _
  rw [← e, cofreeCounit_tensorComponent, restrictedDual_component, tangentFunctional_comp_antipode]
  generalize c.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw =>
    simp only [map_add] at *
    rw [hz, hw, neg_add]
  | tmul x a => simp [LinearMap.tensorComponent_tmul]

end ClassicalFPP.RationalComodule

