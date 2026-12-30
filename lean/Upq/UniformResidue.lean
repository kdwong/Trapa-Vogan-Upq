import Upq.Lemma72
import Upq.UniformDiagonal
import Upq.LeadingLimit

/-! # The parity constraint at an excess of one in a single angular block -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
open Filter Topology
variable {s b : ℤ} {j : Fin n}

theorem Order.last_block (ha : A.Presents D) (hd : D ≠ 0) :
    ∃ j, BlockEnd A.γ j ∧ A.initial j = D :=
  cut_initial (A := A) (R := 0) (by rwa [add_zero]) (by simp [Cut]) hd

namespace Opposition

theorem uniform_odd (ht : tests D) (ha : A.Presents D) (h : Uniform b D)
    (hj : BlockEnd A.γ j) (hc : b+1 < 2*s)
    (hd : occurrences D s = occurrences D (s-1)+1) : Odd (occurrences D s) := by
  obtain ⟨M,hm⟩ := Space.External.simple ((block_end_iff ha.2.1).mp hj)
  obtain ⟨w,hw,h₀,hk⟩ := highest_exists ha.2.1 hm
  obtain ⟨r,a,hr,hn,hu,hf,hpos,_⟩ := diagonal_residue_nonnegative ht ha h.atMost hc hm hw hk h₀
  have hA := above_bound ha h.atMost hc
  have h₁ := (simple_ratio_limit hr (fun k ↦ (hn k).ne') hd).sub hr
  have h₂ := Order.coefficient_limit hA hr (M.mass w) j
  have he : a = leadingRatio D s * A.coefficient (M.mass w) j s := by
    rw [sub_zero] at h₁
    apply tendsto_nhds_unique hf
    apply (h₁.mul h₂).congr
    intro k
    rw [Order.uniform_sum ha h (Order.uniform_mass ha h hj hm.rational hw hk)
      hj (offset_off _ (hn k) (hu k)) (hA.add (hn k)),
      Order.coefficient,Order.angle_eq ha h]
    ring
  have hm' : 0 < M.mass w j := lt_of_le_of_ne
    (inner_self_nonneg (𝕜 := ℂ) (x := M.component j w))
    (Space.mass_nonzero ha.2.1 hm hw hk h₀).symm
  have hh : A.coefficient (M.mass w) j s < 0 :=
    div_neg_of_pos_of_neg hm' (sub_neg.mpr (hA j))
  apply odd_of_nonpositive
  by_contra! hn'
  exact hpos.not_gt (he.trans_lt (mul_neg_of_pos_of_neg hn' hh))

end Opposition
end Upq.Angular
