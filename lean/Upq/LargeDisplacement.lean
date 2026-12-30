import Upq.CutDisplacement
import Upq.SeparateLines

/-! # Conditions on the two independent displacements -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
variable {w : List (Fin n)} {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
open Space
variable {l : List (Fin n)}

structure SplitAt (A : Order n) (u v : Weight n) (a c : ℤ) (w l : List (Fin n)) : Prop where
  sum : u+v = A.γ
  leading : ∀ i, A.γ i ≤ a+c
  labels : A.labels = w ++ l
  prior : ∀ i ∈ w, passage u v a c i ≤ 0
  later : ∀ i ∉ w, 0 ≤ passage u v a c i

namespace SplitAt
variable (h : A.SplitAt u v a c w l)
include h

theorem left (i) (hi : i ∈ w) : v i ≤ c := by
  have ht := h.prior i hi
  have hs := h.leading i
  rw [← h.sum,Pi.add_apply] at hs
  rw [passage,orientationRadius] at ht
  push_cast at ht
  have hk : (a:ℝ) + v i ≤ c + (u i:ℝ) := by linarith
  have : a + v i ≤ c + u i := by exact_mod_cast hk
  omega

theorem right (i) (hi : i ∉ w) : u i ≤ a := by
  have ht := h.later i hi
  have hs := h.leading i
  rw [← h.sum,Pi.add_apply] at hs
  rw [passage,orientationRadius] at ht
  push_cast at ht
  have hk : (c:ℝ) + u i ≤ a + (v i:ℝ) := by linarith
  have : c + u i ≤ a + v i := by exact_mod_cast hk
  omega

theorem diagonal (d : ℕ) :
    ∃ N, ∀ i : Fin d, GoodDiagonal v w N ((c:ℝ)+1+i.rev.val) := by
  have hN : ∀ᶠ q : ℕ in atTop, ∀ j, c+1+d < v j + (q:ℤ) := by
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_ge_atTop (c+2+d-v j).toNat] with q hq
    omega
  obtain ⟨N,hN⟩ := eventually_atTop.mp hN
  refine ⟨N,fun i ↦ ⟨?_,?_⟩⟩
  · intro j hj
    have he : c+1+(i.rev.val:ℤ) - v j ≠ 0 := by have := h.left j hj; omega
    simpa only [Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_natCast,Complex.ofReal_add,
      Complex.ofReal_intCast,Complex.ofReal_one,Complex.ofReal_natCast] using
      Int.cast_ne_zero (α := ℂ) |>.mpr he
  · intro j _ q hq
    have he : c+1+(i.rev.val:ℤ)-v j-q ≠ 0 := by have := hN q hq j; omega
    simpa only [Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_natCast,Complex.ofReal_add,
      Complex.ofReal_intCast,Complex.ofReal_one,Complex.ofReal_natCast] using
      Int.cast_ne_zero (α := ℂ) |>.mpr he

theorem admissible :
    ∀ᶠ p : ℕ in atTop, ∀ q, AdmissibleTravel A.γ (a+c)
      (passage (u-displace w p q) (v+displace w p q) a c) := by
  have ht : ∀ᶠ p : ℕ in atTop, ∀ i, u i - (p:ℤ) ≤ a := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (u i-a).toNat] with p hp
    omega
  filter_upwards [ht] with p hp q
  apply admissible_passage (sum_displace h.sum _) h.leading
  intro i
  rw [Pi.sub_apply,displace]
  split
  · exact hp i
  · have := h.right i ‹_›; omega

end SplitAt
end Order
end Upq.Angular
