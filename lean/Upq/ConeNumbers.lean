import Upq.ConeSequence

/-! # The trace and quadratic Casimir of a compact harmonic -/

noncomputable section
namespace Upq.Angular.Cone
variable {d : ℕ} {b : ℤ} {t : ℝ} {u : ℕ → ℕ → ℂ}
  {k l i j : ℕ} {m z a : ℂ}

/-- The bidegree (k,l) has trace k−l and quadratic Casimir
k(k+d)+l(l+d) for the compact factor of rank d+1. -/
def Label (d : ℕ) (m z : ℂ) (k l : ℕ) : Prop :=
  m = (k:ℂ) - l ∧ z = k*((k:ℂ)+d) + l*((l:ℂ)+d)

theorem Label.unique (h : Label d m z k l) (h' : Label d m z i j) : k = i ∧ l = j := by
  have hm := h.1.symm.trans h'.1
  have hz := h.2.symm.trans h'.2
  have he : ((k:ℂ)-i)*((k:ℂ)+i+l+j+2*d) = 0 := by
    linear_combination hz + ((l:ℂ)+j+d)*hm
  rcases mul_eq_zero.mp he with h₁|h₁
  · have hk : k = i := by exact_mod_cast sub_eq_zero.mp h₁
    subst i
    exact ⟨rfl,by exact_mod_cast (show (l:ℂ) = j by linear_combination -hm)⟩
  have : k+i+l+j+2*d = 0 := by exact_mod_cast h₁
  omega

open Classical in
def multiplier (d : ℕ) (u : ℕ → ℕ → ℂ) (m z : ℂ) : ℂ :=
  if h : ∃ k l, Label d m z k l then u h.choose h.choose_spec.choose else 0

theorem Label.value (u : ℕ → ℕ → ℂ) (h : Label d m z k l) :
    multiplier d u m z = u k l := by
  have he : ∃ k l, Label d m z k l := ⟨k,l,h⟩
  rw [multiplier,dif_pos he]
  obtain ⟨ha,hb⟩ := h.unique he.choose_spec.choose_spec
  exact congrArg₂ u ha.symm hb.symm

theorem flip (d : ℕ) (u : ℕ → ℕ → ℂ) (m z : ℂ) :
    multiplier d (fun i j ↦ u j i) (-m) z = multiplier d u m z := by
  by_cases h : ∃ k l, Label d m z k l
  · obtain ⟨k,l,h⟩ := h
    have he : Label d (-m) z l k := by
      constructor
      · rw [h.1,neg_sub]
      rw [h.2,add_comm]
    rw [h.value,he.value]
  have hn : ¬∃ k l, Label d (-m) z k l := by
    rintro ⟨k,l,hk,hl⟩
    exact h ⟨l,k,by rw [← neg_neg m,hk,neg_sub],by rw [hl,add_comm]⟩
  rw [multiplier,multiplier,dif_neg hn,dif_neg h]

/-- The quadratic satisfied by the split Casimir on a vector
detected by evaluation at the identity. -/
def Equation (d : ℕ) (m z a : ℂ) : Prop :=
  z = m^2 - d*m + 2*a*(a+d-m)

def next (d : ℕ) (z a : ℂ) : ℂ := z + d + 1 + 2*a

theorem Equation.forward (h : Equation d m z a) :
    Equation d (m+1) (next d z a) (a+1) := by
  unfold Equation at *
  rw [next,h]; ring

theorem Equation.roots (h : Equation d m z a) (hk : Label d m z k l) :
    a = k ∨ a = -(l:ℂ) - d := by
  have h₁ : (a-k)*(a-(-(l:ℂ)-d)) = 0 := by
    rw [Equation,hk.1,hk.2] at h
    linear_combination -h/2
  simpa only [mul_eq_zero,sub_eq_zero] using h₁

theorem Label.raise (h : Label d m z k l) :
    Label d (m+1) (next d z k) (k+1) l := by
  simp only [Label,next,h.1,h.2,Nat.cast_succ]
  constructor <;> ring

theorem Label.lower (h : Label d m z k (l+1)) :
    Label d (m+1) (next d z (-(l:ℂ)-1-d)) k l := by
  simp only [Label,next,h.1,h.2,Nat.cast_succ]
  constructor <;> ring

end Upq.Angular.Cone
end
