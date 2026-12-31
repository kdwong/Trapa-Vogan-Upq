import Upq.Aq.DeterminantLine
import Upq.Aq.ExteriorTensor
import ClassicalFPP.ExteriorGradingSpectrum
import ClassicalFPP.RelativeExteriorPair
import Mathlib.LinearAlgebra.Matrix.Dual

/-! # Exterior powers in the category of the algebraic pair -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain TauCeti.Comodule
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {δ : ℤ}

abbrev Wedge (p q m : ℕ) := ⋀[ℂ]^m (Fin (p+q) → ℂ)

/-- The action of the defining or contragredient exterior power. -/
def IsWedge (V : Representations.{0} G.pair) (δ : ℤ) (m : ℕ) :=
  ∃ e : Wedge p q m ≃ₗ[ℂ] V.V, ∀ x v, V.action x (e v) =
    e (LieCochain.exteriorAction (defining G δ x) m v)

/-- The exterior action of the Lie algebra differentiates the exterior
power of the rational compact representation. -/
def wedgeModule (X : Representations.{0} G.pair) (m : ℕ) : Representations.{0} G.pair :=
  ofCoefficients (ModuleCat.of ℂ (⋀[ℂ]^m X.V)) ((exteriorActionLieHom m).comp X.action)
    (exteriorPowerComodule X.coaction m) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_,?_⟩
    · intro D
      change exteriorAction (X.action (G.pair.inclusion D)) m = _
      rw [X.differential]
      exact (differential_exteriorPower X.coaction D m).symm
    · let _ := G.pair.adjoint
      let _ := exteriorPowerComodule X.coaction m
      let _ := tensor ℂ (ℂ ⊗[ℝ] G.A₀) G.g (⋀[ℂ]^m X.V)
      let F := TensorProduct.lift ((exteriorActionLieHom m).comp X.action).toLinearMap
      refine ⟨⟨F,?_⟩,rfl⟩
      apply colinear_of_algebraicPoints G.algebraic.separates
      intro k t
      have e : F.comp (atPoint k (tensor ℂ (ℂ ⊗[ℝ] G.A₀) G.g (⋀[ℂ]^m X.V))) =
          (atPoint k (exteriorPowerComodule X.coaction m)).comp F := by
        apply TensorProduct.ext'
        intro z w
        simp only [LinearMap.comp_apply,atPoint_tensor k G.pair.adjoint
          (exteriorPowerComodule X.coaction m),exteriorPower_atPoint,F,TensorProduct.lift.tmul]
        exact (exteriorAction_natural _ _ _ (X.atPoint_action k z) m w).symm
      exact DFunLike.congr_fun e t

open Matrix
local notation "V" => Fin (p+q) → ℂ

private theorem defining_module (G : UnitaryPair p q) (hd : δ = 1 ∨ δ = -1) :
    ∃ (X : Representations.{0} G.pair) (e : (V) ≃ₗ[ℂ] X.V),
      ∀ z v, X.action z (e v) = e (defining G δ z v) := by
  rcases hd with rfl|rfl
  · exact ⟨DetPower.defining G,LinearEquiv.refl ℂ (V),fun _ _ ↦ rfl⟩
  refine ⟨finiteDualModule G.algebraic.separates (DetPower.defining G),
    dotProductEquiv ℂ _,fun z v ↦ LinearMap.ext fun (w : V) ↦ ?_⟩
  change -(v ⬝ᵥ (G.coords.lie z *ᵥ w)) = defining G (-1) z v ⬝ᵥ w
  rw [defining,if_neg (by decide),LinearMap.neg_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec_transpose,neg_dotProduct,Matrix.dotProduct_mulVec]

theorem defining_wedge (G : UnitaryPair p q) (hd : δ = 1 ∨ δ = -1) (m : ℕ) :
    ∃ X : Representations.{0} G.pair, IsWedge X δ m := by
  obtain ⟨X,e,he⟩ := defining_module G hd
  let b := LinearEquiv.ofBijective (exteriorPower.map m e.toLinearMap)
    ⟨exteriorPower.map_injective_field e.injective,exteriorPower.map_surjective e.surjective⟩
  refine ⟨wedgeModule X m,b,?_⟩
  exact fun z v ↦ (exteriorAction_natural e.toLinearMap (defining G δ z) (X.action z)
    (fun w ↦ (he z w).symm) m v).symm

end Upq.Aq.Pf.WeylTensor
end
