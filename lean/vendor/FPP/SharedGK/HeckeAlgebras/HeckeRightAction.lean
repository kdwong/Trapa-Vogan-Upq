import SharedGK.Modules.Basic
import ClassicalFPP.BernsteinRightAction
import ClassicalFPP.PairHeckeLocalUnits
import ClassicalFPP.BalancedTensor

noncomputable section

open WithConv
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C B ι κ g : Type*} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} {Q : GKCoordinates B g} (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "𝓑" => (CompactHecke.algebra S : Type _)
local notation "W₀" => (weakAlgebra S hS hSfin Q hQ : Type _)
local notation "B⋆" => WithConv (B →ₗ[ℂ] ℂ)
local notation "Aop" => (Module.End ℂ ℋ)ᵐᵒᵖ
local notation "θ₀" => ofTensor S hS hSfin Q hQ
local notation "q₀" => quotient S hS hSfin Q hQ
local notation "ρ" => restrictionRightAction D hD hDfin S hS hSfin r hP hQ

/-- The right action written as a linear family of endomorphisms. -/
def restrictionRightLinear : ℋ₀ →ₗ[ℂ] Module.End ℂ ℋ where
  toFun a := MulOpposite.unop (ρ a)
  map_add' a b := by simp only [map_add, MulOpposite.unop_add]
  map_smul' k a := by simp only [map_smul, MulOpposite.unop_smul, RingHom.id_apply]

local notation "R" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "RE" => rightEnvelopingQuotient D hD hDfin P hP
local notation "RC" => rightCompactQuotient D hD hDfin P hP
local notation "pull" => CompactHecke.pullback r.coordinate.toCoalgHom

theorem restrictionRightLinear_tmul (u : 𝕌) (f : 𝓑) (x : ℋ) :
    R (q₀ (θ₀ (u ⊗ₜ[ℂ] f))) x = RC (pull (f : B⋆)) (RE u x) :=
  congrArg (fun z : Aop ↦ MulOpposite.unop z x)
    (restrictionRightAction_tmul D hD hDfin S hS hSfin r hP hQ u f)

theorem restrictionRightLinear_mul (a b : ℋ₀) (x : ℋ) :
    R (a * b) x = R b (R a x) :=
  congrArg (fun z : Aop ↦ MulOpposite.unop z x) (map_mul ρ a b)

private theorem commute_of_pure {U B O V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup O] [Module ℂ O] [AddCommGroup V] [Module ℂ V]
    (T : U ⊗[ℂ] B →ₗ[ℂ] O) (hT : Function.Surjective T)
    (right : O →ₗ[ℂ] Module.End ℂ V) (L : Module.End ℂ V) (v : V)
    (h : ∀ u f, right (T (u ⊗ₜ[ℂ] f)) (L v) = L (right (T (u ⊗ₜ[ℂ] f)) v))
    (a : O) : right a (L v) = L (right a v) := by
  obtain ⟨z, rfl⟩ := hT a
  let J := right.comp T
  change J z (L v) = L (J z v)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul u f => exact h u f

section Commutes
attribute [local irreducible] restrictionRightLinear rightCompactQuotient rightEnvelopingQuotient ofTensor quotient

theorem restrictionRightLinear_left (a : ℋ₀) (x y : ℋ) : R a (x * y) = x * R a y := by
  let qL : W₀ →ₗ[ℂ] ℋ₀ := { toFun := q₀, map_add' := map_add q₀, map_smul' := map_smul q₀ }
  let T : 𝕌 ⊗[ℂ] 𝓑 →ₗ[ℂ] ℋ₀ := qL.comp θ₀
  have hT : Function.Surjective T :=
    (quotient_surjective S hS hSfin Q hQ).comp (ofTensor_surjective S hS hSfin Q hQ)
  let L : Module.End ℂ ℋ := NonUnitalAlgHom.lmul ℂ ℋ x
  refine commute_of_pure (U := 𝕌) (B := 𝓑) (O := ℋ₀) (V := ℋ) T hT R L y (fun u f ↦ ?_) a
  have h₁ := restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ u f (x * y)
  have h₂ := restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ u f y
  exact h₁.trans ((congrArg (RC (pull (f : B⋆)))
    (rightEnvelopingQuotient_left D hD hDfin P hP u x y)).trans
    ((rightCompactQuotient_left D hD hDfin P hP (pull (f : B⋆)) x (RE u y)).trans
      (congrArg (x * ·) h₂.symm)))


end Commutes

end ClassicalFPP.PairHecke
