import Upq.SlopeBound

/-! # Strict positivity of the difference on the lowest compact type -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Space
variable {γ : Weight n}

theorem highest_slope (hl : L.Simple δ) (hd : Subtract γ δ) (ha : Antitone γ)
    {x : L.Bundle} (hx : x ∈ L.defining.weight γ)
    (hk : ∀ i j, i < j → L.defining.E i j x = 0) (c : ℝ) :
    ∃ k, δ = γ - box k ∧ L.slope c x = ((c-1-(δ k : ℝ)+k.val : ℝ) : ℂ) • x := by
  obtain ⟨_,k,he⟩ := hd
  refine ⟨k,he,?_⟩
  by_cases hn : x = 0
  · simp [hn]
  obtain ⟨M,hm⟩ := External.simple ha
  obtain ⟨e,v,rfl⟩ := External.highestCopy hm hl.rational.defining hx hn hk
  have hM : M.Simple (δ + box k) := by rw [he,sub_add_cancel]; exact hm
  exact e.slope hl hM c v

theorem highest_increment (hl : L.Simple δ) (hd : Subtract A.γ δ)
    (ha : A.Presents D) {a : ℤ} (hb : AtMost (2*a) D)
    {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (hk : ∀ i j, i < j → L.defining.E i j x = 0) :
    ∃ c : ℝ, 0 < c ∧ A.P L (a+1) x - A.P L a x = (c : ℂ) • x := by
  obtain ⟨k,he,hs⟩ := highest_slope hl hd ha.2.1 hx hk ((a:ℝ)+1+a)
  refine ⟨((a:ℝ)+1+a) - 1 - (δ k : ℝ) + k.val,?_,?_⟩
  · exact (show 0 < ((a:ℝ)+1+a) - 1 - (δ k : ℝ) + k.val by
      have hm : A.γ k ≤ 2*a := hb _ (by rw [← ha.1]; exact Multiset.mem_map.mpr ⟨k,mem_univ k,rfl⟩)
      have hi : (A.γ k : ℝ) ≤ 2 * a := by exact_mod_cast hm
      rw [he,Pi.sub_apply,box,if_pos rfl,Int.cast_sub,Int.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) k.val])
  · rw [A.difference hx,hs,add_sub_cancel_left,Complex.ofReal_one,one_smul]

end Space
end Upq.Angular
