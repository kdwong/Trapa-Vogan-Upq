import ClassicalFPP.ProductMultiplicityCoaction
import Mathlib.Algebra.Lie.Prod

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B V M G H : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [AddCommGroup M] [Module ℂ M] [Module A M] [Module B M]
  [IsScalarTower ℂ A M] [IsScalarTower ℂ B M] [SMulCommClass A B M]
  (E : V ⊗[ℂ] (V →ₗ[A] M) ≃ₗ[ℂ] M) (hE : ∀ v f, E (v ⊗ₜ[ℂ] f) = f v)

section Compact

variable [Group G] [Group H] (ρ : Representation ℂ (G × H) M)
  (κ₁ : G →* A) (κ₂ : H →* B)
  (h₁ : ∀ k m, κ₁ k • m = ρ (k, 1) m)
  (h₂ : ∀ l m, κ₂ l • m = ρ (1, l) m)

include E hE h₁ h₂ in
/-- Tensor evaluation intertwines the two factor compact actions with the
original product action in Corollary 10.2. The action identities specialize
by reflexivity to the original factor joint-action algebras. -/
def productTensorEvaluationIntertwiner :
    IntertwiningMap
      (Representation.tprod
        ((algebraActionRepresentation κ₁ V).comp (MonoidHom.fst G H))
        ((algebraActionRepresentation κ₂ (V →ₗ[A] M)).comp (MonoidHom.snd G H))) ρ := by
  refine ⟨E.toLinearMap, fun k => ?_⟩
  apply TensorProduct.ext'
  intro v f
  change E ((κ₁ k.1 • v : V) ⊗ₜ[ℂ] (κ₂ k.2 • f : V →ₗ[A] M)) =
    ρ k (E (v ⊗ₜ[ℂ] f))
  rw [hE, hE]
  change κ₂ k.2 • f (κ₁ k.1 • v) = ρ k (f v)
  rw [f.map_smul, h₂, h₁]
  change (ρ (1, k.2) * ρ (k.1, 1)) (f v) = ρ k (f v)
  rw [← map_mul]
  simp

end Compact

section Lie

variable {g h : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (δ : (g × h) →ₗ⁅ℂ⁆ Module.End ℂ M) (a : g → A) (b : h → B)
  (h₁ : ∀ Z m, a Z • m = δ (Z, 0) m)
  (h₂ : ∀ Y m, b Y • m = δ (0, Y) m)

include hE h₁ h₂ in
/-- Tensor evaluation intertwines the sum of the factor Lie operators with
the original product Lie action. For the native joint-action algebras,
`a Z` and `b Y` are the corresponding Lie generators. -/
theorem productTensorEvaluation_lie (Z : g) (Y : h) (t : V ⊗[ℂ] (V →ₗ[A] M)) :
    E (((Algebra.lsmul ℂ ℂ V (a Z)).rTensor (V →ₗ[A] M) +
      (Algebra.lsmul ℂ ℂ (V →ₗ[A] M) (b Y)).lTensor V) t) = δ (Z, Y) (E t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t s ht hs =>
    simpa only [map_add] using congrArg₂ (fun x y : M => x + y) ht hs
  | tmul v f =>
    rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      map_add, hE, hE, hE]
    change f (a Z • v) + b Y • f v = δ (Z, Y) (f v)
    rw [f.map_smul, h₁, h₂]
    rw [← LinearMap.add_apply, ← map_add]
    congr 1
    ext <;> simp

include hE h₁ h₂ in
/-- The pure-tensor form of the Lie evaluation identity in Corollary 10.2. -/
theorem productTensorEvaluation_lie_tmul (Z : g) (Y : h) (v : V) (f : V →ₗ[A] M) :
    E (Algebra.lsmul ℂ ℂ V (a Z) v ⊗ₜ[ℂ] f +
      v ⊗ₜ[ℂ] Algebra.lsmul ℂ ℂ (V →ₗ[A] M) (b Y) f) = δ (Z, Y) (E (v ⊗ₜ[ℂ] f)) := by
  simpa only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] using
    productTensorEvaluation_lie E hE δ a b h₁ h₂ Z Y (v ⊗ₜ[ℂ] f)

end Lie

end ClassicalFPP
