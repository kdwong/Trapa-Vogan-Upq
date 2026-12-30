import ClassicalFPP.ConjugateComodule
import ClassicalFPP.CoordinateTangentConjugation
import ClassicalFPP.RationalConnectedIntertwiners
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section

open WithConv TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [AddCommGroup V] [Module ℂ V]
  (γ : CoordinateConjugation B) (hB : AlgebraicPointsSeparate B)
  (hconn : ∀ a : B, a * a = a → a = 0 ∨ a = 1)
  (c : TauCeti.Comodule ℂ B V)

local notation "δ" => fun D : AlgebraicGroupLieAlgebra ℂ B ↦
  LinearMap.tensorComponent (tangentFunctional B D)
local notation "e" => ConjugateSpace.of V
local notation "C" => conjugateCoaction γ c hB

include hB hconn in
/-- Infinitesimal invariance of a sesquilinear form implies invariance under
the algebraic points of a connected, point-separated algebraic group. -/
theorem sesquilinear_invariant_of_connected
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v w,
      b (δ (γ.tangent D) (c.coact v)) w + b v (δ D (c.coact w)) = 0)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : V) :
    b (atPoint (γ.point p).ofConv c v) (atPoint p.ofConv c w) = b v w := by
  let _ := c
  let _ := C
  let _ := tensor ℂ B (ConjugateSpace V) V
  let c₁ : TauCeti.Comodule ℂ B ℂ := TauCeti.Comodule.trivial
  let _ := c₁
  let F : (ConjugateSpace V ⊗[ℂ] V) →ₗ[ℂ] ℂ :=
    TensorProduct.lift (b.comp (e).symm.toLinearMap)
  have hF (x y : V) : F (e x ⊗ₜ[ℂ] y) = b x y := by
    change b ((e).symm (e x)) y = b x y
    rw [LinearEquiv.symm_apply_apply]
  have ht (D : AlgebraicGroupLieAlgebra ℂ B) : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (D.val 1) = 0
    simp
  have hz (D : AlgebraicGroupLieAlgebra ℂ B) (x : ℂ) : lieAction (B := B) ℂ D x = 0 := by
    change δ D (x ⊗ₜ[ℂ] (1 : B)) = 0
    rw [LinearMap.tensorComponent_tmul, ht, zero_smul]
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (z : ConjugateSpace V ⊗[ℂ] V) :
      F (lieAction (B := B) (ConjugateSpace V ⊗[ℂ] V) D z) = lieAction ℂ D (F z) := by
    rw [hz]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul x y =>
      obtain ⟨u, rfl⟩ := (e).surjective x
      change F (coactComponent (tangentFunctional B D) (e u ⊗ₜ[ℂ] y)) = 0
      rw [differential_tensor, map_add]
      change F (δ D (conjugateCoactionMap γ c (e u)) ⊗ₜ[ℂ] y) +
        F (e u ⊗ₜ[ℂ] δ D (c.coact y)) = 0
      rw [conjugateCoactionMap_component, γ.functional_tangent, hF, hF]
      exact hb D u y
  have hcol := colinear_of_lieIntertwining_of_connected hB hconn F hd
  have h := atPoint_natural p.ofConv F hcol (e v ⊗ₜ[ℂ] w)
  rw [atPoint_tensor p.ofConv C c, conjugateCoaction_atPoint] at h
  have htr (z : ℂ) : atPoint p.ofConv c₁ z = z := by
    change LinearMap.tensorComponent p.ofConv.toLinearMap (z ⊗ₜ[ℂ] (1 : B)) = z
    simp
  rw [htr, hF, hF] at h
  exact h.symm

end ClassicalFPP.RationalComodule
