import Upq.RootNorm
import Upq.Aq.CompactDominance
import Upq.TauCetiLower

/-! # A symmetric formula for the shifted compact norm -/

noncomputable section
open Finset
namespace Upq.Compact
open Angular Aq.Pf Aq.Pf.CompactWeights
variable {n : ℕ} {a b : Weight n} {V : Space n}

/-- The square of the shifted norm of the dominant rearrangement,
less the square of twice the half sum of the positive roots. -/
def excess (a : Weight n) : ℤ :=
  (∑ i, a i ^ 2) + ∑ i, ∑ j, |a i - a j|

theorem excess_perm (a : Weight n) (σ : Equiv.Perm (Fin n)) : excess (a ∘ σ) = excess a := by
  rw [excess,excess,← Equiv.sum_comp σ (fun i ↦ a i ^ 2),
    ← Equiv.sum_comp σ (fun i ↦ ∑ j, |a i - a j|)]
  exact congrArg ((∑ i, a (σ i) ^ 2) + ·)
    (sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ |a (σ i) - a j|))

def twice (i : Fin n) : ℤ := (n : ℤ) - 1 - 2 * i.val

theorem excess_eq (ha : Antitone a) :
    excess a = (∑ i, a i ^ 2) + 2 * ∑ i, twice i * a i := by
  let f (i j : Fin n) := (if i < j then a i else 0) - (if j < i then a i else 0)
  have eq (i j) : |a i - a j| = f i j + f j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (ha h.le))]
      simp [f,h,h.asymm,sub_eq_add_neg]
    · simp [f]
    · rw [abs_of_nonpos (sub_nonpos.mpr (ha h.le))]
      simp [f,h,h.asymm,sub_eq_add_neg,add_comm]
  have val (i : Fin n) : ∑ j, f i j = twice i * a i := by
    unfold f
    rw [sum_sub_distrib,← sum_filter,← sum_filter,show univ.filter (i < ·) = Ioi i by ext; simp,
      show univ.filter (· < i) = Iio i by ext; simp,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      Fin.card_Ioi,Fin.card_Iio,← sub_mul]
    congr 1
    unfold twice
    omega
  unfold excess
  simp_rw [eq,sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ f j i),two_mul]
  simp_rw [val]

theorem excess_norm (ha : Antitone a) :
    rowNorm (fun i ↦ (a i:ℝ)) = (excess a:ℝ) + rowNorm (0 : Fin n → ℝ) := by
  rw [excess_eq ha,rowNorm,rowNorm]
  push_cast
  simp only [twice,Pi.zero_apply,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,
    Int.cast_ofNat,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

theorem excess_strict (hb : V.Simple b) (ha : Antitone a) {x : V.V}
    (hx : x ∈ V.weight a) (hn : x ≠ 0) (hne : a ≠ b) : excess a < excess b := by
  have h : Dominated a b := Space.External.dominance hb hx hn
  have he := CompactWeights.total hb hx hn
  have hc : Antitone (@twice n) := by intro i j hij; unfold twice; omega
  rw [excess_eq ha,excess_eq hb.dominant]
  exact add_lt_add_of_lt_of_le (h.strict ha he hne) (mul_le_mul_of_nonneg_left (h.test he hc) (by decide))

theorem excess_le (hb : V.Simple b) {x : V.V} (hx : x ∈ V.weight a) (hn : x ≠ 0) :
    excess a ≤ excess b := by
  let σ := Tuple.sort (fun i ↦ -a i)
  have ha : Antitone (a ∘ σ) := fun _ _ hij ↦
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i ↦ -a i) hij)
  rw [← excess_perm a σ]
  by_cases he : a ∘ σ = b
  · exact (congrArg excess he).le
  have hv : 0 < Module.finrank ℂ (V.weight a) := Module.finrank_pos_iff.mpr
    ⟨⟨⟨x,hx⟩,0,fun h ↦ hn (congrArg Subtype.val h)⟩⟩
  have hp := hv.trans_le (rearrange_le hb.rational (enum_comp σ a).symm)
  have := Module.finrank_pos_iff.mp hp
  obtain ⟨y,hy⟩ := exists_ne (0 : V.weight (a ∘ σ))
  exact (excess_strict hb ha y.property (fun h ↦ hy (Subtype.ext h)) he).le

end Upq.Compact
end
