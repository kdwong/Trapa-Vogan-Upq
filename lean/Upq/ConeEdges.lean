import Upq.ConeNumbers

/-! # The two possible transitions in a tensor product with the defining representation -/

noncomputable section
namespace Upq.Angular.Cone
variable {d : ℕ} {b : ℤ} {t : ℝ} {u : ℕ → ℕ → ℂ}
  {k l i j : ℕ} {m z a : ℂ}

private def Edge (d : ℕ) (m z a : ℂ) : Prop :=
  ∃ k l : ℕ, (Label d m z k l ∧ a = k) ∨ (Label d m z k (l+1) ∧ a = -(l:ℂ)-1-d)

private theorem edge_in (h : Equation d m z a) (he : z = m^2 + d*m → a = m)
    (hv : Label d m z k l) : Edge d m z a := by
  rcases h.roots hv with h₁|h₁
  · exact ⟨k,l,Or.inl ⟨hv,h₁⟩⟩
  cases l with
  | zero =>
    have ha := he (by rw [hv.1,hv.2]; push_cast; ring)
    exact ⟨k,0,Or.inl ⟨hv,by rw [ha,hv.1,Nat.cast_zero,sub_zero]⟩⟩
  | succ l => exact ⟨k,l,Or.inr ⟨hv,by rw [h₁,Nat.cast_succ]; ring⟩⟩

private theorem negative (h : Equation d m z a) (hv : Label d (m+1) (next d z a) k l)
    (ha : a+1 = -(l:ℂ)-d) : Edge d m z a := by
  have hm : m = (k:ℂ) - (l+1) := by linear_combination hv.1
  have he : a = -(l:ℂ)-1-d := by linear_combination ha
  refine ⟨k,l,Or.inr ⟨⟨by rw [hm,Nat.cast_succ],?_⟩,he⟩⟩
  unfold Equation at h
  rw [h,he,hm,Nat.cast_succ]
  ring

private theorem edge_out (h : Equation d m z a) (hp : 0 ≤ (a*(a+d-m)).re)
    (hv : Label d (m+1) (next d z a) k l) : Edge d m z a := by
  rcases h.forward.roots hv with ha|ha
  · cases k with
    | zero =>
      have he : a = -1 := by rw [Nat.cast_zero] at ha; linear_combination ha
      have hm : m = -(l:ℂ)-1 := by
        have := hv.1
        rw [Nat.cast_zero] at this
        linear_combination this
      rw [he,hm,show (-1:ℂ)*(-1+d-(-(l:ℂ)-1)) = -((d:ℂ)+l) by ring,
        Complex.neg_re,Complex.add_re,Complex.natCast_re,Complex.natCast_re] at hp
      have h₀ : d + l = 0 := by
        exact_mod_cast (show (d:ℝ) + l = 0 by
          linarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) l])
      exact negative h hv (by rw [he,show d = 0 by omega,show l = 0 by omega]; simp)
    | succ k =>
      rw [Nat.cast_succ] at ha
      have he := add_right_cancel ha
      have hm : m = (k:ℂ) - l := by
        have := hv.1
        rw [Nat.cast_succ] at this
        linear_combination this
      refine ⟨k,l,Or.inl ⟨⟨hm,?_⟩,he⟩⟩
      unfold Equation at h
      rw [h,hm,he]; ring
  exact negative h hv ha

theorem transition (hu : Solution d b t u) (h : Equation d m z a)
    (hp : 0 ≤ (a*(a+d-m)).re) (he : z = m^2 + d*m → a = m) :
    multiplier d u (m+1) (next d z a) * (a + ((minusHalf d b + t : ℝ) : ℂ)) =
    multiplier d u m z * (a + ((minusHalf d b - t : ℝ) : ℂ)) := by
  by_cases ha : Edge d m z a
  · obtain ⟨k,l,h₁|h₁⟩ := ha
    · obtain ⟨hk,rfl⟩ := h₁
      rw [hk.raise.value,hk.value]
      have hh := hu.left k l
      push_cast at *
      linear_combination hh
    obtain ⟨hk,rfl⟩ := h₁
    rw [hk.lower.value,hk.value]
    have hh := hu.right k l
    unfold minusHalf plusHalf at *
    push_cast at *
    linear_combination hh
  have h₁ : ¬∃ k l, Label d m z k l :=
    fun ⟨_,_,hk⟩ ↦ ha (edge_in h he hk)
  have h₂ : ¬∃ k l, Label d (m+1) (next d z a) k l :=
    fun ⟨_,_,hk⟩ ↦ ha (edge_out h hp hk)
  rw [multiplier,multiplier,dif_neg h₂,dif_neg h₁,zero_mul,zero_mul]

end Upq.Angular.Cone
end
