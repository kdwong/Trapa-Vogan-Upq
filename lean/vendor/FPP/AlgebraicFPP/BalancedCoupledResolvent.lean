import AlgebraicFPP.BalancedCoupled

/-! The two triangular equations for the resolvent and their trace. -/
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

variable {x : ι → ℝ} {a s b : ℝ} {v : (ι → ℝ) × (ι → ℝ)}

theorem coupled_resolvent (h : s • v - coupled x a v = b • ((1,0) : V)) :
    s • (v.1 + v.2) - triangular x (v.1 + v.2) = b • (1 : D) ∧
    (1-s) • v.1 - triangular x v.1 =
      (total v.1) • (1 : D) - (s-a) • (v.1 + v.2) := by
  have e : s • v.1 - (coupled x a v).1 = b • (1 : D) := congrArg Prod.fst h
  have t : s • v.2 - (coupled x a v).2 = 0 := by
    have ht : s • v.2 - (coupled x a v).2 = b • (0 : D) := congrArg Prod.snd h
    exact ht.trans (smul_zero _)
  constructor
  · rw [← coupled_sum x a v,smul_add]
    rw [add_sub_add_comm,e,t,add_zero]
  have he := sub_eq_zero.mp t
  change s • v.2 = (triangular x v.1 + (a-1) • v.1 +
    total v.1 • (1 : D)) + a • v.2 at he
  have he' : triangular x v.1 = s • v.2 - a • v.2 - total v.1 • (1 : D) -
      (a-1) • v.1 := by
    rw [he]
    abel
  rw [he']
  module

theorem coupled_resolvent_trace (h : s • v - coupled x a v = b • ((1,0) : V)) :
    (2*s-1) * (delta x s * numerator x (1-s)) * source v =
      (s-a) * b * (delta x s * numerator x (1-s) - numerator x s * delta x (1-s)) := by
  obtain ⟨hr,hd⟩ := coupled_resolvent h
  have e := row_identity x (v.1 + v.2) s
  rw [hr,map_smul,smul_eq_mul,row_one] at e
  have f := row_identity x v.1 (1-s)
  rw [hd,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,row_one] at f
  have j := row_identity x (v.1 + v.2) (1-s)
  rw [show (1-s) • (v.1+v.2) - triangular x (v.1+v.2) =
      b • (1 : D) - (2*s-1) • (v.1+v.2) by rw [← hr]; module,
    map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,row_one] at j
  rw [source_apply]
  linear_combination
    -(s-a) * delta x (1-s) * e - (2*s-1)*delta x s * f +
      (s-a)*delta x s * j

end BalancedTrace

end ClassicalFPP
