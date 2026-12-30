import ClassicalFPP.ParabolicPBWProjection
import ClassicalFPP.EnvelopingAdjunction

/-! Parabolic evaluation on the module induced from a Levi subalgebra. -/
noncomputable section
open LieAlgebra CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

namespace ParabolicPBW

variable {g V : Type} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  {p l m : LieSubalgebra ℂ g}
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- Projection to the Levi factor gives a parabolic morphism
from induction out of the Levi, equal to the identity on generators. -/
theorem exists_levi_counit (hc : IsCompl p.toSubmodule m.toSubmodule)
    (r : p →ₗ⁅ℂ⁆ l) (h : l ≤ p)
    (hr : ∀ x : l, r (LieSubalgebra.inclusion h x) = x)
    (hn : ∀ (x : l) (y : m), ⁅(x : g), (y : g)⁆ ∈ m)
    (σ : l →ₗ⁅ℂ⁆ Module.End ℂ V) (ρ : p →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hf : ∀ x, σ (r x) = ρ x) :
    ∃ f : compactLieInducedModule l σ →ₗ[ℂ] V,
      (∀ x : p, ∀ w, f (ι (x : g) • w) = ρ x (f w)) ∧
      ∀ v, f (compactLieInducedGenerator l σ v) = v := by
  let a := UniversalEnvelopingAlgebra.lift ℂ σ
  let C := a.toLinearMap.comp (projection hc r)
  have hi : a.comp (inc r) = UniversalEnvelopingAlgebra.lift ℂ ρ := by
    apply (UniversalEnvelopingAlgebra.lift_unique ℂ _ _).mp
    funext y
    simp only [Function.comp_apply,AlgHom.comp_apply,TauCeti.UniversalEnvelopingAlgebra.map_ι,
      a,UniversalEnvelopingAlgebra.lift_ι_apply,hf]
  have hp (t : U p) (u : U g) : C (inc p.incl t * u) =
      UniversalEnvelopingAlgebra.lift ℂ ρ t * C u := by
    change a (projection hc r _) = _ * a (projection hc r u)
    rw [projection_left,map_mul,← hi]
    rfl
  have he (x : l) (u : U g) : C (u * ι (x : g)) = C u * σ x := by
    change a (projection hc r _) = a (projection hc r u) * σ x
    rw [projection_right_levi hc r h hr hn,map_mul]
    simp only [a,UniversalEnvelopingAlgebra.lift_ι_apply]
  obtain ⟨F,hF,_⟩ := existsUnique_inducedToCoinduced ρ σ C hp he
  refine ⟨(EnvelopingCoinduction.counit p ρ).comp (F.restrictScalars ℂ),?_,?_⟩
  · intro x w
    change EnvelopingCoinduction.counit p ρ (F (ι (x : g) • w)) =
      ρ x (EnvelopingCoinduction.counit p ρ (F w))
    rw [map_smul]
    exact EnvelopingCoinduction.counit_intertwines p ρ x (F w)
  intro v
  change F (compactLieInducedGenerator l σ v) (1 : U g) = v
  rw [hF]
  change a (projection hc r 1) v = v
  rw [projection_one,map_one,Module.End.one_apply]

end ParabolicPBW

end ClassicalFPP
