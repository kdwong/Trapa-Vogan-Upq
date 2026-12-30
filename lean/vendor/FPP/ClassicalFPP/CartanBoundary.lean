import ClassicalFPP.RelativeLieChain

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)

local instance (n : ℕ) : AddCommGroup (Chains W U n) :=
  TensorProduct.addCommGroup

local notation "δ" => boundary ρ b
local notation "D" => diagonalChainAction ρ b
local notation "ρᵛ" => dualCoefficientAction ρ

/-- In degree zero the boundary after prepending a vector is the negative diagonal action. -/
theorem boundary_chainInsertion_zero (hsk : ∀ x y, b y x = -b x y) (x : W) :
    (δ 0).comp (chainInsertion x 0) = -D x 0 := by
  let e : (Chains W U 0 →ₗ[ℂ] Chains W U 0) ≃ₗ[ℂ]
      Cochain W (U →ₗ[ℂ] Chains W U 0) 0 := chainHomEquiv
  let I : Chains W U 0 →ₗ[ℂ] Chains W U 0 := LinearMap.id
  have hδ := cochainOfMap_boundary ρ b hsk I
  have hD := cochainOfMap_diagonalChainAction ρ b x I
  rw [show I = LinearMap.id from rfl, LinearMap.id_comp] at hδ hD
  apply e.injective
  rw [map_neg]
  change cochainOfMap ((δ 0).comp (chainInsertion x 0)) = -cochainOfMap (D x 0)
  rw [cochainOfMap_chainInsertion, hδ, hD]
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro u
  simpa only [AlternatingMap.neg_apply, LinearMap.neg_apply, neg_neg] using
    congrArg (fun f : Cochain W (U →ₗ[ℂ] Chains W U 0) 0 ↦ f v u) (cartan_zero ρᵛ b x (cochainOfMap I))

/-- The chain Cartan identity for the Chevalley–Eilenberg boundary. -/
theorem boundary_chainInsertion (hsk : ∀ x y, b y x = -b x y) (x : W) (n : ℕ) :
    (δ (n + 1)).comp (chainInsertion x (n + 1)) + (chainInsertion x n).comp (δ n) =
      -D x (n + 1) := by
  let e : (Chains W U (n + 1) →ₗ[ℂ] Chains W U (n + 1)) ≃ₗ[ℂ]
      Cochain W (U →ₗ[ℂ] Chains W U (n + 1)) (n + 1) := chainHomEquiv
  let I : Chains W U (n + 1) →ₗ[ℂ] Chains W U (n + 1) := LinearMap.id
  have hδ := cochainOfMap_boundary ρ b hsk I
  have hD := cochainOfMap_diagonalChainAction ρ b x I
  have hi := cochainOfMap_chainInsertion x I
  rw [show I = LinearMap.id from rfl, LinearMap.id_comp] at hδ hD hi
  apply e.injective
  rw [map_add, map_neg]
  change cochainOfMap ((δ (n + 1)).comp (chainInsertion x (n + 1))) +
    cochainOfMap ((chainInsertion x n).comp (δ n)) = -cochainOfMap (D x (n + 1))
  rw [cochainOfMap_chainInsertion, hδ, cochainOfMap_boundary ρ b hsk, hi, hD]
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro u
  simpa only [AlternatingMap.neg_apply, LinearMap.neg_apply, neg_neg] using
    congrArg (fun f : Cochain W (U →ₗ[ℂ] Chains W U (n + 1)) (n + 1) ↦ f v u) (cartan ρᵛ b hsk x (cochainOfMap I))

end ClassicalFPP.LieCochain
