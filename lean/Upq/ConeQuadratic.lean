import Upq.ConeEdges
import Upq.ConeBoundary

/-! # The two roots of the split Casimir at a residual invariant functional -/

noncomputable section
open ClassicalFPP Finset Module
open scoped ComplexConjugate
namespace Upq.Angular.Cone
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open Upq.Compact.Split
variable {X : Fin (d+1) → Fin (d+1) → End ℂ V} {B : Metric V}
  {S T : Submodule ℂ V} {m z a : ℂ}

variable {f : V →ₗ[ℂ] ℂ} {v : Fin (d+1) → V}

namespace Fixed
variable (hf : Fixed X f) (hc : CompactAction X B) (hs : Stable X S)
  (h : Scalar X S m z) (hv : ∀ i, v i ∈ S) (ha : coupled X v = a • v)
include hf hc hs h

private theorem cross (j : Fin d) {y : V} (hy : y ∈ S) :
    ∑ i, f (X i 0 (X j.succ i y)) = (m - d) * f (X j.succ 0 y) := by
  have he (i : Fin d) : f (X i.succ 0 (X j.succ i.succ y)) = -f (X j.succ 0 y) := by
    have e := congrArg f (hc.bracket i.succ 0 j.succ i.succ y)
    simpa only [map_sub,hf j i,if_pos rfl,if_neg (Fin.succ_ne_zero j).symm,
      if_true,map_neg,map_zero,sub_zero,zero_sub] using e
  rw [Fin.sum_univ_succ,hf.axis h (hs _ _ _ hy)]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem column {y : V} (hy : y ∈ S) :
    ∑ i, f (X i 0 (X 0 i y)) =
      (m-d) * f (X 0 0 y) + (z-m^2+d*m)/2 * f y := by
  rw [Fin.sum_univ_succ,hf.axis h (hs _ _ _ hy),hf.axis h hy]
  linear_combination (hf.moment hc hs h hy)/2

include hv ha

private theorem equation (hn : f (v 0) ≠ 0) : Equation d m z a := by
  have eval : (∑ i, f (X i 0 (v i))) = a * f (v 0) := by
    rw [← map_sum,← coupled_apply,ha,Pi.smul_apply,map_smul,smul_eq_mul]
  have sq : (∑ j, ∑ i, f (X i 0 (X j i (v j)))) = a * (a * f (v 0)) := by
    rw [sum_comm]
    simp only [← map_sum,← coupled_apply,ha,Pi.smul_apply,map_smul,smul_eq_mul]
    rw [← mul_sum,eval]
  rw [Fin.sum_univ_succ] at eval sq
  rw [hf.column hc hs h (hv 0)] at sq
  simp only [fun j ↦ hf.cross hc hs h j (hv j.succ),← mul_sum] at sq
  unfold Equation
  apply mul_right_cancel₀ hn
  linear_combination 2 * sq - 2 * (m-d) * eval

theorem step [FiniteDimensional ℂ S] (hn : f (v 0) ≠ 0)
    {b : ℤ} {t : ℝ} {u : ℕ → ℕ → ℂ} (hu : Solution d b t u) :
    multiplier d u (m+1) (next d z a) * (a + ((minusHalf d b + t : ℝ) : ℂ)) =
    multiplier d u m z * (a + ((minusHalf d b - t : ℝ) : ℂ)) := by
  have hq := hf.equation hc hs h hv ha hn
  obtain ⟨hp,he⟩ := hf.boundary hc hs h (hv 0) hn
  apply transition hu hq
  · have hh : z-m^2+d*m = 2*(a*(a+d-m)) := by unfold Equation at hq; rw [hq]; ring
    rw [hh,two_mul,Complex.add_re] at hp
    linarith
  intro hz
  have hall := congrArg f (congrFun ha 0)
  rw [coupled_apply,Fin.sum_univ_succ,map_add,hf.axis h (hv 0),map_sum,Pi.smul_apply,
    map_smul,smul_eq_mul,sum_eq_zero (fun i _ ↦ he hz i _ (hv i.succ)),add_zero] at hall
  exact mul_right_cancel₀ hn hall.symm

end Fixed
end Upq.Angular.Cone
end
