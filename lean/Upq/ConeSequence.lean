import Upq.HarmonicTransition

/-! # Harmonic scalars at singular parameters -/

noncomputable section
namespace Upq.Angular
variable {d : ℕ} {b : ℤ} {t : ℝ}

private theorem string_solution (a t : ℝ) (ht : 0 ≤ t) :
    ∃ f : ℕ → ℂ, (∃ k, f k ≠ 0) ∧ (0 < a → f 0 = 1) ∧
      ∀ k : ℕ, ((a+k+t : ℝ) : ℂ) * f (k+1) = ((a+k-t : ℝ) : ℂ) * f k := by
  classical
  by_cases hr : ∀ k : ℕ, a+k+t ≠ 0
  · let f (k) := (coneScalar a t k : ℂ)
    have he : f 0 = 1 := by simp [f,coneScalar]
    refine ⟨f,⟨0,by rw [he]; exact one_ne_zero⟩,fun _ ↦ he,fun k ↦ ?_⟩
    have hn := Complex.ofReal_ne_zero.mpr (hr k)
    simp only [f,coneScalar,Finset.prod_range_succ,Complex.ofReal_mul,Complex.ofReal_div]
    field_simp
  push Not at hr
  obtain ⟨s,hs⟩ := hr
  let f : ℕ → ℂ := fun k ↦ if s < k then coneScalar (a+s+1) t (k-(s+1)) else 0
  refine ⟨f,⟨s+1,by simp [f,coneScalar]⟩,fun h ↦ False.elim (by linarith [Nat.cast_nonneg (α := ℝ) s]),fun k ↦ ?_⟩
  rcases lt_trichotomy k s with hk|rfl|hk
  · simp [f,show ¬ s < k+1 by omega,hk.not_gt]
  · simp [f,hs]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have he : a + ((s+1+j : ℕ) : ℝ) = a+s+1+j := by push_cast; ring
  have hp : 0 < a+s+1+j+t := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  simp only [f,if_pos (show s < s+1+j+1 by omega),if_pos (show s < s+1+j by omega),
    show s+1+j+1-(s+1)=j+1 by omega,show s+1+j-(s+1)=j by omega,coneScalar,
    Finset.prod_range_succ,Complex.ofReal_mul,Complex.ofReal_div,he]
  field_simp

/-- The two first-order equations also hold at the unused bidegrees
in dimension one. -/
structure Solution (d : ℕ) (b : ℤ) (t : ℝ) (u : ℕ → ℕ → ℂ) : Prop where
  nonzero : ∃ k l, allowed d k l ∧ u k l ≠ 0
  left : ∀ k l : ℕ, ((minusHalf d b+k+t : ℝ) : ℂ) * u (k+1) l =
    ((minusHalf d b+k-t : ℝ) : ℂ) * u k l
  right : ∀ k l : ℕ, ((plusHalf d b+l+t : ℝ) : ℂ) * u k (l+1) =
    ((plusHalf d b+l-t : ℝ) : ℂ) * u k l

theorem Solution.relations {u} (h : Solution d b t u) : ConeRelations d b t u :=
  ⟨h.nonzero,fun i j _ ↦ h.left i j,fun i j _ ↦ h.right i j⟩

theorem cone_solution (d : ℕ) (b : ℤ) (ht : 0 ≤ t) : ∃ u, Solution d b t u := by
  obtain ⟨f,⟨k,hk⟩,h₁,hf⟩ := string_solution (minusHalf d b) t ht
  obtain ⟨g,⟨l,hl⟩,h₂,hg⟩ := string_solution (plusHalf d b) t ht
  refine ⟨fun i j ↦ f i * g j,⟨?_,?_,?_⟩⟩
  · by_cases h : 0 < minusHalf d b
    · exact ⟨0,l,.inr (.inl rfl),mul_ne_zero (by rw [h₁ h]; exact one_ne_zero) hl⟩
    have hp : 0 < plusHalf d b := by
      unfold minusHalf at h
      unfold plusHalf
      linarith [Nat.cast_nonneg (α := ℝ) d]
    exact ⟨k,0,.inr (.inr rfl),mul_ne_zero hk (by rw [h₂ hp]; exact one_ne_zero)⟩
  · intro i j
    rw [← mul_assoc,hf, mul_assoc]
  intro i j
  rw [mul_left_comm,hg,mul_left_comm]

end Upq.Angular
end
