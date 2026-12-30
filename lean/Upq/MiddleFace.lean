import Upq.CrossingWeights
import Upq.FrontRestriction
import Upq.CommutingFactors

/-! # The highest face for two intervals separated by a single label -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n a b : ℕ} {S : Sides n a b} {M : Space (n+1)}

namespace Space
/-- The negative transpose action in an arbitrary set of coordinates. -/
abbrev transposed (M : Space n) (e : Fin a → Fin n) : Space a where
  V := M.V
  E i j := -M.E (e j) (e i)

theorem Rational.transposed {M : Space n} (h : M.Rational) {e : Fin a → Fin n}
    (he : Function.Injective e) : (M.transposed e).Rational := by
  refine ⟨?_,?_,?_⟩
  · intro i j k l x
    simp only [Space.transposed,LinearMap.neg_apply,map_neg,neg_neg]
    rw [h.bracket]
    simp only [he.eq_iff]
    split_ifs <;> simp
    abel
  · intro i j x y
    change ⟪-M.E (e j) (e i) x,y⟫_ℂ = ⟪x,-M.E (e i) (e j) y⟫_ℂ
    rw [inner_neg_left,inner_neg_right,h.hermitian]
  · intro x
    refine Submodule.span_mono ?_ (h.integral x)
    rintro v ⟨γ,hγ⟩
    refine ⟨fun i ↦ -γ (e i),fun i ↦ ?_⟩
    change -M.E (e i) (e i) v = ((-γ (e i):ℤ):ℂ) • v
    rw [hγ,Int.cast_neg,neg_smul]

theorem Rational.separate {M : Space n} (h : M.Rational) {i j u v : Fin n}
    (hu : j ≠ u) (hv : i ≠ v) (p : M.V) :
    M.E i j (M.E u v p) = M.E u v (M.E i j p) := by
  apply sub_eq_zero.mp
  rw [h.bracket,if_neg hu,if_neg hv,sub_zero]

end Space

namespace Sides
variable (S M) (c : ℤ)

def face : Submodule ℂ M.V where
  carrier := {v | M.E S.mark S.mark v = (c:ℂ) • v ∧
    (∀ i, M.E (S.l i) S.mark v = 0) ∧ ∀ k, M.E S.mark (S.r k) v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    exact ⟨by rw [map_add,hv.1,hw.1,smul_add],fun i ↦ by rw [map_add,hv.2.1,hw.2.1,add_zero],
      fun k ↦ by rw [map_add,hv.2.2,hw.2.2,add_zero]⟩
  smul_mem' := by
    intro d v hv
    exact ⟨by rw [map_smul,hv.1,smul_comm],fun i ↦ by rw [map_smul,hv.2.1,smul_zero],
      fun k ↦ by rw [map_smul,hv.2.2,smul_zero]⟩

variable {S M c} (hm : M.Rational)
include hm

theorem face_cross {v : M.V} (hv : v ∈ S.face M c) (i k) : M.E (S.l i) (S.r k) v = 0 := by
  have h := hm.bracket (S.l i) S.mark S.mark (S.r k) v
  rw [hv.2.1,hv.2.2,map_zero,map_zero,if_pos rfl,if_neg (S.lr i k).ne,sub_zero,sub_zero] at h
  exact h.symm

theorem face_left (S : Sides n a b) (c : ℤ) :
    (M.transposed S.l).Stable (S.face M c) := by
  intro i j v hv
  apply Submodule.neg_mem
  refine ⟨?_,fun u ↦ ?_,fun k ↦ ?_⟩
  · rw [hm.separate (S.l_lt j).ne' (S.l_lt i).ne',hv.1,map_smul]
  · have h := hm.bracket (S.l u) S.mark (S.l j) (S.l i) v
    rw [hv.2.1,map_zero,sub_zero,if_neg (S.l_lt j).ne',hv.2.1] at h
    simpa using h
  · rw [hm.separate (S.lr j k).ne' (S.l_lt i).ne',hv.2.2,map_zero]

theorem face_right (S : Sides n a b) (c : ℤ) :
    (M.subrank S.r).Stable (S.face M c) := by
  intro i j v hv
  change M.E (S.r i) (S.r j) v ∈ S.face M c
  refine ⟨?_,fun u ↦ ?_,fun k ↦ ?_⟩
  · rw [hm.separate (S.lt_r i).ne (S.lt_r j).ne,hv.1,map_smul]
  · rw [hm.separate (S.lt_r i).ne (S.lr u j).ne,hv.2.1,map_zero]
  · have h := hm.bracket S.mark (S.r k) (S.r i) (S.r j) v
    rw [hv.2.2,map_zero,sub_zero,if_neg (S.lt_r j).ne,hv.2.2] at h
    simpa using h

end Sides
end Upq.Angular
