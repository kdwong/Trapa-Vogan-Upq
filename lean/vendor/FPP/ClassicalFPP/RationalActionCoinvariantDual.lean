import ClassicalFPP.RationalActionCoinvariants
import ClassicalFPP.RationalFiniteDualMap
import ClassicalFPP.RationalTopLieCycles

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B W U : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (hB : AlgebraicPointsSeparate B)
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (τ : W →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ U))
  (hτ : ∀ x φ u, τ x φ u = -φ (ρ x u))

include hf hτ in
/-- The actual contragredient family intertwines the rational point actions. -/
theorem contragredientAction_atPoint (p : B →ₐ[ℂ] ℂ) (x : W) (φ : Module.Dual ℂ U) :
    atPoint p (finiteDual d hB) (τ x φ) =
      τ (atPoint p c x) (atPoint p (finiteDual d hB) φ) := by
  apply LinearMap.ext
  intro u
  let q : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  change (atPoint q.ofConv (finiteDual d hB) (τ x φ)) u =
    (τ (atPoint q.ofConv c x) (atPoint q.ofConv (finiteDual d hB) φ)) u
  simp only [finiteDual_atPoint, hτ]
  rw [hf, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]

variable [FiniteDimensional ℂ W]

local notation "cQ" => actionCoinvariantComodule c d ρ hB hf
local notation "cD" => finiteDual d hB
local notation "hD" => contragredientAction_atPoint c d ρ hB hf τ hτ
local notation "cI" => actionInvariantComodule c (cD) τ hB (hD)

/-- Rational compact coaction on the contragredient invariant subspace. -/
abbrev contragredientInvariantComodule : TauCeti.Comodule ℂ B (actionInvariantSubmodule τ) := cI

set_option backward.isDefEq.respectTransparency false in
/-- The canonical identification between the dual of Lie coinvariants and
contragredient invariants respects the rational compact coactions. -/
def rationalDualActionCoinvariantsHom :
    letI := finiteDual (cQ) hB
    letI := cI
    Hom ℂ B (Module.Dual ℂ (ActionCoinvariants ρ)) (actionInvariantSubmodule τ) := by
  letI := d
  letI := cQ
  letI := finiteDual (cQ) hB
  letI := cD
  letI := cI
  let e := dualActionCoinvariantsEquiv ρ τ hτ
  let f := finiteDualHom d (cQ) hB (actionCoinvariantProjection c d ρ hB hf)
  have he (φ : Module.Dual ℂ (ActionCoinvariants ρ)) :
      (e φ : Module.Dual ℂ U) = f.toLinearMap φ := rfl
  refine ⟨e.toLinearMap, colinear_of_algebraicPoints hB
    (c := finiteDual (cQ) hB) (d := cI) e.toLinearMap ?_⟩
  intro p φ
  apply Subtype.ext
  calc
    (e (atPoint p (finiteDual (cQ) hB) φ) : Module.Dual ℂ U) =
        f.toLinearMap (atPoint p (finiteDual (cQ) hB) φ) := he _
    _ = atPoint p (cD) (f.toLinearMap φ) :=
      (atPoint_natural p f.toLinearMap f.map_coact φ).symm
    _ = atPoint p (cD) (e φ : Module.Dual ℂ U) := congrArg (atPoint p (cD)) (he φ).symm
    _ = (atPoint p (cI) (e φ) : Module.Dual ℂ U) :=
      atPoint_natural p (actionInvariantSubmodule τ).subtype
        (actionInvariantSubmodule_colinear c (cD) τ hB (hD)) (e φ)

@[simp] theorem rationalDualActionCoinvariantsHom_toLinearMap :
    letI := finiteDual (cQ) hB
    letI := cI
    (rationalDualActionCoinvariantsHom c d ρ hB hf τ hτ).toLinearMap =
      (dualActionCoinvariantsEquiv ρ τ hτ).toLinearMap := rfl

@[simp] theorem rationalDualActionCoinvariantsHom_apply
    (φ : Module.Dual ℂ (ActionCoinvariants ρ)) (u : U) :
    letI := finiteDual (cQ) hB
    letI := cI
    (rationalDualActionCoinvariantsHom c d ρ hB hf τ hτ φ : Module.Dual ℂ U) u =
      φ ((actionCoinvariantRelations ρ).mkQ u) := rfl

end ClassicalFPP.LieCochain
