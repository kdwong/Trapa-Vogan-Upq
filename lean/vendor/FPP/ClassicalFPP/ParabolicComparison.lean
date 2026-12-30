import ClassicalFPP.OppositeParabolicRoots
import ClassicalFPP.ParabolicPBWProjection
import ClassicalFPP.ParabolicEnvelopingComparison

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- The relative PBW projection for the parabolic and its opposite. -/
abbrev envelopingProjection : U 𝔤 →ₗ[ℂ] U Q.l :=
  ParabolicPBW.projection Q.isCompl_parabolic_oppositeRadical Q.projection

theorem envelopingProjection_right_opposite (u : U 𝔤) (x : Q.oppositeParabolic) :
    Q.envelopingProjection (u * ι (x : 𝔤)) =
      Q.envelopingProjection u * ι (Q.oppositeLeviProjection x) := by
  obtain ⟨X, A, e⟩ := Q.exists_opposite_split x
  rw [e, map_add, mul_add, map_add, Q.oppositeLeviProjection_apply x X A e]
  rw [ParabolicPBW.projection_right_levi Q.isCompl_parabolic_oppositeRadical Q.projection
    Q.levi_le_parabolic Q.projection_levis Q.lie_mem_oppositeRadical,
    ParabolicPBW.projection_right_radical_ι Q.isCompl_parabolic_oppositeRadical Q.projection u A,
    add_zero]

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Knapp–Vogan's comparison on enveloping-algebra modules for the actual
opposite parabolic. A Levi coefficient module is inflated on both sides. -/
theorem existsUnique_oppositeEnvelopingComparison (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃! F : compactLieInducedModule Q.oppositeParabolic (σ.comp Q.oppositeLeviProjection) →ₗ[U 𝔤]
        envelopingCoinduced Q.q (σ.comp Q.projection),
      ∀ (v : V) (u : U 𝔤),
        F (compactLieInducedGenerator Q.oppositeParabolic (σ.comp Q.oppositeLeviProjection) v) u =
          UniversalEnvelopingAlgebra.lift ℂ σ (Q.envelopingProjection u) v := by
  let a := UniversalEnvelopingAlgebra.lift ℂ σ
  let C := a.toLinearMap.comp Q.envelopingProjection
  have hi : a.comp (inc Q.projection) =
      UniversalEnvelopingAlgebra.lift ℂ (σ.comp Q.projection) := by
    apply (UniversalEnvelopingAlgebra.lift_unique ℂ _ _).mp
    funext Y
    simp only [Function.comp_apply, AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      a, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]
  apply existsUnique_inducedToCoinduced (σ.comp Q.projection) (σ.comp Q.oppositeLeviProjection) C
  · intro t u
    change a (Q.envelopingProjection (inc Q.q.incl t * u)) =
      UniversalEnvelopingAlgebra.lift ℂ (σ.comp Q.projection) t * a (Q.envelopingProjection u)
    rw [ParabolicPBW.projection_left, map_mul, ← hi]
    rfl
  · intro X u
    change a (Q.envelopingProjection (u * ι (X : 𝔤))) =
      a (Q.envelopingProjection u) * σ (Q.oppositeLeviProjection X)
    rw [Q.envelopingProjection_right_opposite, map_mul]
    simp only [a, UniversalEnvelopingAlgebra.lift_ι_apply]

end ClassicalFPP.ProperThetaStableParabolic
