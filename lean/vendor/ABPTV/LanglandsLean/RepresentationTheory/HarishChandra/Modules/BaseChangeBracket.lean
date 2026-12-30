import Mathlib.Algebra.Lie.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic

open scoped TensorProduct

namespace Langlands.HarishChandra

/-- The linear extension of a bracket-preserving map preserves brackets.

Blueprint: harish_chandra.base_change_bracket
-/
theorem liftBaseChange_map_lie {R A L M : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra A M] [Module R M] [IsScalarTower R A M]
    (d : L →ₗ[R] M) (hd : ∀ X Y, d ⁅X, Y⁆ = ⁅d X, d Y⁆) (z w : A ⊗[R] L) :
    d.liftBaseChange A ⁅z, w⁆ = ⁅d.liftBaseChange A z, d.liftBaseChange A w⁆ := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [zero_lie (L := A ⊗[R] L) w, map_zero, zero_lie]
  | tmul a X =>
    induction w using TensorProduct.induction_on with
    | zero => rw [lie_zero (a ⊗ₜ[R] X), map_zero, lie_zero]
    | tmul b Y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.liftBaseChange_tmul,
        hd, smul_lie, lie_smul, smul_smul, mul_comm a b]
    | add z w hz hw => rw [lie_add (a ⊗ₜ[R] X) z w, map_add, map_add, lie_add, hz, hw]
  | add u v hu hv => simp only [add_lie u v w, map_add, add_lie, hu, hv]

end Langlands.HarishChandra
