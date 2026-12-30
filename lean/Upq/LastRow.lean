import Upq.LastReflected
import Upq.ReflectedFirst
import Upq.RelabelPolynomial
import Upq.DirectMixed

/-! # The implication of Section 14 in the strict range of Section 18 -/

namespace Upq.Angular.Opposition
open Multiset

theorem last_row : oneSigns.LastRow := by
  intro D y a hs hr hv hh hp hp' hq ht hmix
  have hb : AtMost y.dual.γ (dual D) := fun w hw ↦ (hs.1 w hw).le
  have hr' : ∀ w ∈ dual D, w.diameter < y.dual.diameter := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hw
    have he := hr u hu
    simp only [Row.diameter,Row.dual] at he ⊢
    omega
  have h₀ : positive (dual D) := (dual_positive D).mpr hp
  have h₁ : positive (y.dual ::ₘ dual D) := by
    rw [← dual_cons,dual_positive]
    exact hp'
  have h₂ : polynomial (dual (dual D)) a := by rw [dual_dual]; exact hq
  have h₃ : polynomial (dual D) (y.dual.v+1) := by
    rw [show y.dual.v+1 = 1-y.u by simp only [Row.dual]; omega]
    exact ht
  have h₄ : mixedOne D a y.u := hmix
  change polynomial (y ::ₘ D) a
  intro n B hB M hm
  cases n with
  | zero =>
    have h := B.card _ hB
    simp at h
  | succ n =>
    have hC : B.Presents (dual (y.dual ::ₘ dual D)) := by
      rw [dual_cons,Row.dual_dual,dual_dual]
      exact hB
    obtain ⟨A,ha,he,π,hπ⟩ := Order.reflected_first hC hb hr'
    have hc := A.card _ ha
    simp only [dual,card_map] at hc
    have hh' : 0 < (n:ℤ)+a+y.dual.v := by simp only [Row.dual]; omega
    have hv' : 0 < a+y.dual.u := by simp only [Row.dual]; omega
    apply hπ.poly hm
    apply Order.last_reflected ha (fun i ↦ hb _ (ha.1 ▸ A.mem_rows i)) he h₀ h₃ h₂ _ hh' hv' h₁ hm
    intro N hn
    rw [show y.dual.v+1 = 1-y.u by simp only [Row.dual]; omega]
    exact h₄ _ ha _ hn

end Upq.Angular.Opposition
