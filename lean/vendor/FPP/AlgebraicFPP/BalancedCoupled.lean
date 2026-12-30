import AlgebraicFPP.BalancedTransitions

/-! The matrix of the two noncompact transitions and the two compact actions. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]
local notation "D" => ι → ℝ
local notation "V" => (ι → ℝ) × (ι → ℝ)

/-- The two diagonal coefficient families in a column with prescribed
source row. The scalar shift is the content of the block. -/
def coupled (x : ι → ℝ) (a : ℝ) : Module.End ℝ (V) where
  toFun v := ((1-a) • v.1 - (total v.1) • (1 : D) + second x a v.2,
    first x a v.1 + a • v.2)
  map_add' v w := by
    apply Prod.ext
    · change (1-a) • (v.1+w.1) - total (v.1+w.1) • (1 : D) +
        second x a (v.2+w.2) = _
      rw [map_add,map_add,smul_add,add_smul]
      change _ = ((1-a) • v.1 - total v.1 • (1 : D) + second x a v.2) +
        ((1-a) • w.1 - total w.1 • (1 : D) + second x a w.2)
      abel
    · change first x a (v.1+w.1) + a • (v.2+w.2) =
        (first x a v.1 + a • v.2) + (first x a w.1 + a • w.2)
      rw [map_add,smul_add]
      abel
  map_smul' c v := by
    apply Prod.ext
    · change (1-a) • (c • v.1) - total (c • v.1) • (1 : D) +
        second x a (c • v.2) = c • ((1-a) • v.1 - total v.1 • (1 : D) + second x a v.2)
      rw [map_smul,map_smul,smul_eq_mul,smul_comm (1-a),mul_smul,smul_add,smul_sub]
    · change first x a (c • v.1) + a • c • v.2 = c • (first x a v.1 + a • v.2)
      rw [map_smul,smul_comm a,smul_add]

theorem coupled_apply (x : ι → ℝ) (a : ℝ) (d t : D) :
    coupled x a (d,t) = ((1-a) • d - total d • (1 : D) + second x a t,
      first x a d + a • t) := rfl

theorem coupled_sum (x : ι → ℝ) (a : ℝ) (v : V) :
    (coupled x a v).1 + (coupled x a v).2 = triangular x (v.1 + v.2) := by
  obtain ⟨d,t⟩ := v
  rw [coupled_apply,map_add]
  change (1-a) • d - total d • (1 : D) + (triangular x t - a • t) +
    (triangular x d + (a-1) • d + total d • (1 : D) + a • t) = triangular x d + triangular x t
  module

def source : (V) →ₗ[ℝ] ℝ := total.comp (LinearMap.fst ℝ (D) (D))

theorem source_apply (v : V) : source v = total v.1 := rfl

def target : Module.End ℝ (V) := (LinearMap.inr ℝ (D) (D)).comp (LinearMap.snd ℝ (D) (D))

theorem target_apply (v : V) : target v = (0,v.2) := rfl

end BalancedTrace

end ClassicalFPP
