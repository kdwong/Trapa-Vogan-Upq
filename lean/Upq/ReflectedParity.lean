import Upq.ReflectedInverse
import Upq.UniformSlope
import Upq.ParityLimit
import Upq.UniformResidue

/-! # The equality case in Lemma 12.4 -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Opposition
variable {b a s : ℤ} (ht : tests D) (h : Uniform b D) (he : auxiliary D a)
include ht h he

theorem reflected_parity (ha : A.Presents D) {j : Fin n} (hj : BlockEnd A.γ j)
    (hs : s+a = b+1) (hl : a < s) (hd : occurrences D s = occurrences D (s-1)) :
    Even (occurrences D s) := by
  obtain ⟨M,hm⟩ := Space.External.simple ((block_end_iff ha.2.1).mp hj)
  obtain ⟨w,hw,h₀,hk⟩ := highest_exists ha.2.1 hm
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (Nat.zero_le j.val).trans_lt j.isLt)
  have hp : 0 < M.mass w j := lt_of_le_of_ne
    (inner_self_nonneg (𝕜 := ℂ) (x := M.component j w))
    (Space.mass_nonzero ha.2.1 hm hw hk h₀).symm
  obtain ⟨r,hr,hr',hu⟩ := approach
  apply parity_limit hl hs hd hp hn hr (fun k ↦ (hr' k).ne')
  intro k
  let z := (s:ℝ) + r k
  have hu' : (s:ℝ) < z := lt_add_of_pos_right _ (hr' k)
  have hz : (a:ℝ) < z := lt_trans (by exact_mod_cast hl) hu'
  have hs' : (s:ℝ)+a = (b:ℝ)+1 := by exact_mod_cast hs
  have hc : (b:ℝ)+1 ≤ z+a := by linarith
  have hlat : OffLattice z := offset_off s (hr' k) (hu k)
  have hoff : A.Off z := ⟨fun _ ↦ hlat _,fun _ ↦ hlat _⟩
  obtain ⟨y,hy,hf⟩ := hoff.solve hm.rational hw
  have hc' : 0 < (z-a)*(z+a-b-1+n) :=
    mul_pos (sub_pos.mpr hz) (by linarith)
  have hi := reflected_inverse ht ha h.atMost he hz hc ⟨hm.dominant,j,rfl⟩ hm
    hw hk hy hf hc' (Order.uniform_difference ha h hm hw hk z a)
  have hA : A.Above z := (above_bound ha h.atMost (s := s) (by omega)).add (hr' k)
  rw [Order.uniform_norm ha h hj hm.rational hw hk,
    Order.scalar_order ha.2.1 hm.rational hw hk hoff hf,
    ← Order.mass_sum ha.2.1 hm hw hk h₀,Order.uniform_sum ha h
      (Order.uniform_mass ha h hj hm.rational hw hk) hj hlat hA] at hi
  exact hi

end Opposition
end Upq.Angular
