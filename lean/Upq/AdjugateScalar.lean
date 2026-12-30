import Upq.ClearedEntry
import Upq.AdjugateMetric

/-! # Highest-weight coefficient at a marked endpoint -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order

theorem adjugate_scalar (ha : Antitone A.γ) (hl : L.Rational)
    (hx : x ∈ L.defining.weight A.γ) (hk : ∀ i j, i < j → L.defining.E i j x = 0) (t : ℝ) :
    (⟪x,A.adjugate L t x⟫_ℂ).re = ∑ i, L.mass x i * A.minor t i := by
  have hc : Continuous (fun t ↦ (⟪x,A.adjugate L t x⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner (A.adjugate_cont L continuous_const))
  refine A.off_ext hc (continuous_finsetSum _ fun i _ ↦
    (continuous_const (y := L.mass x i)).mul (A.minor_continuous i)) ?_ t
  intro z hz
  obtain ⟨y,_,hy⟩ := hz.solve hl hx
  have he := A.adjugate_P L z y
  rw [hy] at he
  change (⟪x,A.adjugate L z x⟫_ℂ).re = ∑ i, L.mass x i * A.minor z i
  rw [he,inner_smul_right,Complex.re_ofReal_mul,scalar_order ha hl hx hk hz hy,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← hz.clear]
  ring

theorem minor_zero (h : t = (A.upperEnd j:ℝ) ∨ t = (A.lowerEnd j:ℝ)) (hij : i < j) :
    A.minor t i = 0 := by
  unfold minor cleared
  rcases h with hu|hv
  · rw [prod_eq_zero (f := fun k ↦ t-A.upperEnd k) (mem_Ioi.mpr hij) (sub_eq_zero.mpr hu),
      mul_zero,zero_mul]
  · rw [prod_eq_zero (f := fun k ↦ t-A.lowerEnd k) (mem_Ioi.mpr hij) (sub_eq_zero.mpr hv),
      mul_zero,mul_zero]

theorem adjugate_marked (ha : Antitone A.γ) (hl : L.Simple (A.γ-box j))
    (hx : x ∈ L.defining.weight A.γ) (hk : ∀ i k, i < k → L.defining.E i k x = 0)
    (h : t = (A.upperEnd j:ℝ) ∨ t = (A.lowerEnd j:ℝ)) :
    (⟪x,A.adjugate L t x⟫_ℂ).re = L.mass x j * A.minor t j := by
  rw [adjugate_scalar ha hl.rational hx hk,sum_eq_single j]
  · intro i _ hij
    rcases hij.lt_or_gt with hi|hi
    · rw [minor_zero h hi,mul_zero]
    by_cases hn : x = 0
    · simp [hn,mass]
    simp [mass,(greatest_component ha hl hx hk hn).2 i hi]
  · simp

end Order
end Upq.Angular
