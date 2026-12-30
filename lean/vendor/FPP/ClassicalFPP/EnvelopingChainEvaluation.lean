import ClassicalFPP.EnvelopingChainResolution
import ClassicalFPP.LieCochainNaturality

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {g V E : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  (ρ : g →ₗ[ℂ] Module.End ℂ V) (b : g →ₗ[ℂ] g →ₗ[ℂ] g)
  (hsk : ∀ x y, b y x = -b x y) {n : ℕ}

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

include hsk in
/-- Evaluation at the enveloping unit compares the two boundaries when a Lie generator
on the enveloping factor transfers to the negative action on the coefficient. -/
theorem envelopingBoundary_evaluation
    (L : Chains g U n →ₗ[ℂ] V →ₗ[ℂ] E) (F : Chains g V n →ₗ[ℂ] E)
    (h₁ : ∀ w v, L (w ⊗ₜ[ℂ] (1 : U)) v = F (w ⊗ₜ[ℂ] v))
    (hι : ∀ x w v, L (w ⊗ₜ[ℂ] ι x) v = -L (w ⊗ₜ[ℂ] (1 : U)) (ρ x v))
    (xs : Fin (n + 1) → g) (v : V) :
    L (boundary envelopingChainAction b n (exteriorPower.ιMulti ℂ (n + 1) xs ⊗ₜ[ℂ] (1 : U))) v =
      F (boundary ρ b n (exteriorPower.ιMulti ℂ (n + 1) xs ⊗ₜ[ℂ] v)) := by
  let ev : (U →ₗ[ℂ] V →ₗ[ℂ] E) →ₗ[ℂ] V →ₗ[ℂ] E := LinearMap.applyₗ (R := ℂ) (M₂ := V →ₗ[ℂ] E) (1 : U)
  have hr (x : g) (ys : Fin n → g) :
      ev (dualCoefficientAction envelopingChainAction x (cochainOfMap L ys)) =
        dualCoefficientAction ρ x (ev (cochainOfMap L ys)) := by
    apply LinearMap.ext
    intro v'
    let w := exteriorPower.ιMulti ℂ n ys
    change (dualCoefficientAction envelopingChainAction x (cochainOfMap L ys) (1 : U)) v' =
      dualCoefficientAction ρ x (cochainOfMap L ys (1 : U)) v'
    simp only [dualCoefficientAction_apply, envelopingChainAction_apply, one_mul,
      LinearMap.neg_apply, cochainOfMap_apply, TensorProduct.tmul_neg, map_neg, neg_neg]
    exact hι x w v'
  have hcoeff : ev.compAlternatingMap (cochainOfMap L) = cochainOfMap F := by
    apply AlternatingMap.ext
    intro ys
    apply LinearMap.ext
    intro v'
    exact h₁ (exteriorPower.ιMulti ℂ n ys) v'
  have h := differential_natural_on (dualCoefficientAction ρ) b
    (dualCoefficientAction envelopingChainAction) b hsk hsk LinearMap.id ev
    (fun _ _ ↦ rfl) (cochainOfMap L) hr
  rw [AlternatingMap.compLinearMap_id, AlternatingMap.compLinearMap_id, hcoeff,
    ← cochainOfMap_boundary envelopingChainAction b hsk,
    ← cochainOfMap_boundary ρ b hsk] at h
  exact congrArg (fun f : Cochain g (V →ₗ[ℂ] E) (n + 1) ↦ f xs v) h

end ClassicalFPP.LieCochain

