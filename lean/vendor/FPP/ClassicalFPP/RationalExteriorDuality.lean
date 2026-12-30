import ClassicalFPP.RationalExteriorPower
import ClassicalFPP.RationalFiniteDual

noncomputable section

open WithConv TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (c : TauCeti.Comodule ℂ B W) (hB : AlgebraicPointsSeparate B)

local instance finiteExteriorForDuality (n : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^n W) :=
  Module.Finite.of_basis ((Module.finBasis ℂ W).exteriorPower n)

local notation "E" => exteriorPowerComodule c
/-- The contragredient of a finite exterior power. -/
abbrev exteriorPowerDualComodule (n : ℕ) : TauCeti.Comodule ℂ B (Module.Dual ℂ (⋀[ℂ]^n W)) :=
  finiteDual (E n) hB

local notation "Eᵛ" => exteriorPowerDualComodule c hB

/-- The tensor product of an exterior power with the dual of the top exterior power. -/
abbrev exteriorDeterminantSource (j k : ℕ) :
    TauCeti.Comodule ℂ B ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) :=
  letI := E j
  letI := Eᵛ (j + k)
  tensor ℂ B _ _

/-- The determinant-twisted exterior contraction is colinear. -/
theorem exteriorDeterminantDuality_colinear {j k : ℕ} (hm : Module.finrank ℂ W = j + k) :
    ((exteriorDeterminantDuality hm).toLinearMap.rTensor B).comp
      (exteriorDeterminantSource c hB j k).coact =
        (Eᵛ k).coact.comp (exteriorDeterminantDuality hm).toLinearMap := by
  let F := (exteriorDeterminantDuality hm).toLinearMap
  have hp (r : WithConv (B →ₐ[ℂ] ℂ))
      (z : (⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) :
      F (atPoint r.ofConv (exteriorDeterminantSource c hB j k) z) = atPoint r.ofConv (Eᵛ k) (F z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a ω =>
      apply LinearMap.ext
      intro y
      have ht : atPoint r.ofConv (exteriorDeterminantSource c hB j k) (a ⊗ₜ[ℂ] ω) =
          atPoint r.ofConv (E j) a ⊗ₜ[ℂ] atPoint r.ofConv (Eᵛ (j + k)) ω :=
        atPoint_tensor r.ofConv (E j) (Eᵛ (j + k)) a ω
      rw [ht]
      change exteriorDeterminantDuality hm (atPoint r.ofConv (E j) a ⊗ₜ[ℂ] atPoint r.ofConv (Eᵛ (j + k)) ω) y =
        atPoint r.ofConv (Eᵛ k) (exteriorDeterminantDuality hm (a ⊗ₜ[ℂ] ω)) y
      rw [exteriorDeterminantDuality_tmul, finiteDual_atPoint, finiteDual_atPoint, exteriorDeterminantDuality_tmul]
      have hw (v : ⋀[ℂ]^j W) :
          atPoint (r⁻¹).ofConv (E (j + k)) (wedgeProduct v y) =
            wedgeProduct (atPoint (r⁻¹).ofConv (E j) v) (atPoint (r⁻¹).ofConv (E k) y) := by
        simp only [exteriorPower_atPoint, wedgeProduct_natural]
      rw [hw, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  apply LinearMap.ext
  intro z
  apply tensor_eq_of_algebraicPoints hB
  intro q
  change LinearMap.tensorComponent q.toLinearMap
      (F.rTensor B ((exteriorDeterminantSource c hB j k).coact z)) =
    LinearMap.tensorComponent q.toLinearMap ((Eᵛ k).coact (F z))
  rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact hp (toConv q) z


end ClassicalFPP.RationalComodule
