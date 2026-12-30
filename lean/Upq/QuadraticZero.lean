import Upq.FirstZero
import Mathlib.Tactic.FieldSimp

/-! # A first zero allowing an initially singular nonnegative form -/

noncomputable section
open Set
namespace Upq.Hermitian
variable {V : Type} [TopologicalSpace V] {S : Set V}

/-- At the left endpoint use the maximum of the constant and linear
terms. For positive parameters this modification preserves the negative set. -/
theorem quadratic_zero (hS : IsCompact S) {a b c : V → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h₀ : ∀ v ∈ S, 0 ≤ a v) (hd : ∀ v ∈ S, a v = 0 → 0 < b v)
    {x : V} (hx : x ∈ S) (hn : c x < 0) :
    ∃ s : ℝ, 0 < s ∧ (∀ v ∈ S, 0 ≤ a v + s*b v + s^2*c v) ∧
      ∃ v ∈ S, a v + s*b v + s^2*c v = 0 := by
  let l : ℝ → V → ℝ := fun t v ↦ (1-t)*b v + t*c v
  let q : ℝ → V → ℝ := fun t v ↦ (1-t)^2*a v + t*l t v
  let f : ℝ → V → ℝ := fun t v ↦ max (q t v) (l t v)
  have hcont : Continuous (fun p : ℝ × V ↦ f p.1 p.2) := by
    unfold f q l
    fun_prop
  have hstart (v : V) (hv : v ∈ S) : 0 < f 0 v := by
    simp only [f,q,l,sub_zero,one_pow,one_mul,zero_mul,add_zero]
    rcases (h₀ v hv).eq_or_lt with h|h
    · exact (hd v hv h.symm).trans_le (le_max_right _ _)
    · exact h.trans_le (le_max_left _ _)
  have hend : f 1 x < 0 := by simpa [f,q,l] using hn
  obtain ⟨t,ht,hpos,v,hv,he⟩ := first_zero hS hcont hstart hx hend
  have hp (u) (hu : u ∈ S) : 0 ≤ q t u := by
    by_contra! h
    have hl : l t u < 0 := by
      by_contra! h'
      exact h.not_ge (add_nonneg (mul_nonneg (sq_nonneg _) (h₀ u hu)) (mul_nonneg ht.1.le h'))
    exact (hpos u hu).not_gt (max_lt h hl)
  have hv' := le_antisymm ((le_max_left (q t v) (l t v)).trans he.le) (hp v hv)
  have ht' := sub_pos.mpr ht.2
  let s := t/(1-t)
  have h (u) : (1-t)^2 * (a u + s*b u + s^2*c u) = q t u := by
    unfold s q l
    field_simp
    ring
  refine ⟨s,div_pos ht.1 ht',fun u hu ↦
    nonneg_of_mul_nonneg_right (by rw [h]; exact hp u hu) (pow_pos ht' 2),v,hv,?_⟩
  exact (mul_eq_zero.mp ((h v).trans hv')).resolve_left (pow_pos ht' 2).ne'

end Upq.Hermitian
