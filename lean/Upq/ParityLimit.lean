import Upq.LeadingLimit

/-! # Taking the inverse bound to the reflected point -/

noncomputable section
open Filter Topology
namespace Upq.Angular

theorem parity_limit {D : Rows} {s a b : ℤ} (ha : a < s) (hs : s+a = b+1)
    (hc : occurrences D s = occurrences D (s-1))
    {p m : ℝ} (hp : 0 < p) (hm : 0 < m)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    (h : ∀ k, let z := (s:ℝ)+r k
        (z-a)*(z+a-b-1+m) * ((ratio D z-1)*(p/((b:ℝ)+1-2*z))) ≤ m*p) :
    Even (occurrences D s) := by
  have ht := (tendsto_const_nhds (x := (s:ℝ))).add hr
  rw [add_zero] at ht
  have hl : (a:ℝ) < s := by exact_mod_cast ha
  have he : (s:ℝ)+a = (b:ℝ)+1 := by exact_mod_cast hs
  have hne : (b:ℝ)+1-2*s ≠ 0 := by linarith
  have hq := regular_ratio_limit hr hn hc
  have h₁ {x : ℝ} : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
  have hg := ((ht.sub (h₁ (x := (a:ℝ)))).mul
    ((((ht.add (h₁ (x := (a:ℝ)))).sub (h₁ (x := (b:ℝ)))).sub (h₁ (x := 1))).add
      (h₁ (x := m)))).mul ((hq.sub (h₁ (x := 1))).mul
        ((h₁ (x := p)).div ((h₁ (x := (b:ℝ)+1)).sub ((h₁ (x := 2)).mul ht)) hne))
  have hh := le_of_tendsto hg (Filter.Eventually.of_forall h)
  apply even_of_nonnegative
  have hx : ((s:ℝ)-a)*(s+a-b-1+m) *
      ((leadingRatio D s-1)*(p/((b:ℝ)+1-2*s))) = m*p*(1-leadingRatio D s) := by
    rw [show (s:ℝ)+a-b-1+m = m by linarith,show (b:ℝ)+1-2*s = -((s:ℝ)-a) by linarith]
    have := (sub_pos.mpr hl).ne'
    field_simp
    ring
  rw [hx] at hh
  have h' := le_of_mul_le_mul_left (hh.trans_eq (mul_one (m*p)).symm) (mul_pos hm hp)
  linarith

end Upq.Angular
