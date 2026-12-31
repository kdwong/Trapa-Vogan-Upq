import Upq.LowestNorm
import Upq.PrincipalWeights

/-! # The unique minimum of the compact norm for bounded angular labels -/

noncomputable section
open ClassicalFPP Finset
namespace Upq
open Angular Upq.Compact
variable {p q : ℕ} {G : UnitaryPair p q} {T : Representations.{0} G.pair}
    {γ : Weight q} {ν : Fin q → ℝ} {σ : Equiv.Perm (Fin q)}

namespace Axes
variable (a : Axes p q)

theorem split_sum (f : Fin p → ℤ) :
    ∑ i, f i = (∑ i, f (a.upper i)) + ∑ j, f (a.extra j) := by
  rw [← Equiv.sum_comp a,Fintype.sum_sum_type]

theorem residual_zero (u : Weight p) (hu : ∀ k, u (a.extra k) = 0) :
    excess u = excess (u ∘ a.upper) + 2 * ∑ i, ((p-q : ℕ):ℤ) * |u (a.upper i)| := by
  rw [excess,a.split_sum,a.split_sum (fun i ↦ ∑ j, |u i - u j|)]
  simp_rw [a.split_sum (fun j ↦ |u _ - u j|)]
  simp only [hu,sub_zero,zero_sub,abs_neg,abs_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sum_add_distrib,
    Function.comp_apply,excess,← Finset.mul_sum]
  ring

theorem paired_bound (u : Weight p) (v : Weight q)
    (hu : ∀ k, u (a.extra k) = 0) (he : ∀ i, u (a.upper i) + v i = γ i)
    (hb : ∀ i, |γ i| ≤ ((p-q : ℕ):ℤ)) :
    excess γ + 2 * ∑ i, u (a.upper i) ^ 2 ≤ excess u + excess v := by
  rw [a.residual_zero u hu]
  let w := u ∘ a.upper
  have hs : ∑ i, (γ i ^ 2 + 2 * w i ^ 2) ≤
      ∑ i, (w i ^ 2 + v i ^ 2 + 2 * (((p-q : ℕ):ℤ) * |w i|)) := by
    apply sum_le_sum
    intro i _
    have h : γ i * w i ≤ ((p-q : ℕ):ℤ) * |w i| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _))
    have he' : w i + v i = γ i := he i
    rw [← he'] at h ⊢
    nlinarith only [h]
  have ht : ∑ i, ∑ j, |γ i - γ j| ≤
      ∑ i, ∑ j, (|w i - w j| + |v i - v j|) := by
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    rw [← he i,← he j,add_sub_add_comm]
    exact abs_add_le _ _
  unfold excess
  simp only [w,Function.comp_apply,sum_add_distrib,← Finset.mul_sum] at hs ht ⊢
  omega

end Axes

/-- If a compact type has norm no greater than the lower type, every
nonzero evaluation on a weight vector has zero upper weight. -/
theorem UnitaryPair.Flag.minimum (F : G.Flag T γ ν σ) (ha : Antitone γ)
    (hb : ∀ i, |γ i| ≤ ((p-q : ℕ):ℤ)) {μ : Dominant p q}
    (ho : G.Occurs T μ) (hle : μ.val.cost ≤ (dominantLower p ha).val.cost) :
    μ = dominantLower p ha := by
  obtain ⟨a,b,h₁,h₂,rfl⟩ := Compact.rows μ
  obtain ⟨A,hA⟩ := Space.External.simple h₁
  obtain ⟨B,hB⟩ := Space.External.simple h₂
  obtain ⟨u,v,⟨x,hx,hn⟩,⟨y,hy,hm⟩,he,hu⟩ := F.weights hA hB ho
  have ht := F.a.paired_bound u v hu he hb
  have hle' : excess a + excess b ≤ excess γ := by
    rw [cost_eq,cost_eq] at hle
    change rowNorm (fun i ↦ (a i:ℝ)) + rowNorm (fun i ↦ (b i:ℝ)) ≤
      rowNorm 0 + rowNorm (fun i ↦ (γ i:ℝ)) at hle
    rw [excess_norm h₁,excess_norm h₂,excess_norm ha] at hle
    exact_mod_cast (show (excess a:ℝ) + (excess b:ℝ) ≤ (excess γ:ℝ) by linarith)
  have h₃ := excess_le hA hx hn
  have h₄ := excess_le hB hy hm
  have hzero (i : Fin q) : u (F.a.upper i) = 0 := by
    have hi : u (F.a.upper i) ^ 2 ≤ ∑ j, u (F.a.upper j) ^ 2 :=
      single_le_sum (f := fun j ↦ u (F.a.upper j) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
    by_contra hh
    have := sq_pos_of_ne_zero hh
    omega
  have hΓ : v = γ := by simpa only [hzero,zero_add] using funext he
  have hU : u = 0 := by
    funext i
    obtain ⟨j,rfl⟩ := F.a.surjective i
    exact Sum.rec (fun i ↦ hzero i) (fun k ↦ hu k) j
  subst u v
  have hz : excess (0 : Weight p) = 0 := by simp [excess]
  have htop : (0 : Weight p) = a := by
    by_contra ne
    have := excess_strict hA (fun _ _ _ ↦ le_rfl) hx hn ne
    omega
  have hbot : γ = b := by
    by_contra ne
    have := excess_strict hB ha hy hm ne
    omega
  subst a b
  exact Subtype.ext (congrArg₂ UnitaryWeight.mk (by funext i; simp) rfl)

end Upq
end
