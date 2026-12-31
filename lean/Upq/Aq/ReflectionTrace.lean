import Upq.Aq.CharacterTrace
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.LinearCombination

/-! # Weyl reflections on traces of diagonal operators -/

noncomputable section
open LinearMap
namespace Upq.Aq.Pf.WeylTensor
variable {α V : Type} [AddCommGroup V] [Module ℂ V]
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "E" => Module.End ℂ V

private theorem eigen_product (H X Y : E) (k j : ℤ)
    (hx : ⁅H,X⁆ = (2*k) • X) (hy : ⁅H,Y⁆ = (2*j) • Y) :
    ⁅H,X*Y⁆ = (2*(k+j)) • (X*Y) := by
  have h : ⁅H,X*Y⁆ = ⁅H,X⁆*Y + X*⁅H,Y⁆ := by
    simp only [Ring.lie_def,mul_sub,sub_mul,mul_assoc]
    abel
  rw [h,hx,hy,smul_mul_assoc,mul_smul_comm,mul_add,add_smul]

/-- The sum of the two diagonal operators is fixed by the reflection,
and their difference is a sum of vectors of adjoint weights 2 and −2.
Only words of total weight zero can have a nonzero trace. -/
theorem reflection_trace (H : E) (A B : α → E)
    (h : ∀ i, ⁅H,B i⁆ = -⁅H,A i⁆ ∧ ⁅H,⁅H,A i⁆⁆ = (A i - B i) + (A i - B i))
    (l : Tests α) :
    trace ℂ V (operators A l) = trace ℂ V (operators B l) := by
  suffices ∀ (X : E) (k : ℤ), ⁅H,X⁆ = (2*k) • X →
      trace ℂ V (X * operators A l) = (-1:ℂ)^k * trace ℂ V (X * operators B l) by
    simpa using this 1 0 (by simp [Ring.lie_def])
  induction l with
  | nil =>
    intro X k hx
    change trace ℂ V (X * 1) = _ * trace ℂ V (X * 1)
    by_cases hk : k = 0
    · simp [hk]
    have hz := congrArg (trace ℂ V) hx
    rw [Ring.lie_def,map_sub,trace_mul_comm,sub_self,map_zsmul,eq_comm,
      zsmul_eq_mul,mul_eq_zero] at hz
    simp [hz.resolve_left (by simp [hk])]
  | cons a l ih =>
    intro X k hx
    let U := A a.1 + a.2 • (1 : E)
    let W := B a.1 + a.2 • (1 : E)
    let D := U - W
    let T := ⁅H,A a.1⁆
    have ho : ⁅H,(1:E)⁆ = 0 := by simp [Ring.lie_def]
    have hu : ⁅H,U⁆ = T := by simp [U,T,lie_smul,ho]
    have hw : ⁅H,W⁆ = -T := by simp [W,T,lie_smul,ho,(h a.1).1]
    have ht : ⁅H,T⁆ = D + D := by simp [T,(h a.1).2,D,U,W]
    have hd : ⁅H,D⁆ = T + T := by rw [show D = U-W from rfl,lie_sub,hu,hw,sub_neg_eq_add]
    have step (Y : E) (j : ℤ) (hy : ⁅H,Y⁆ = (2*j) • Y) :=
      ih (X*Y) (k+j) (eigen_product H X Y k j hx hy)
    have h₀ := step (U+W) 0 (by rw [lie_add,hu,hw]; simp)
    have hp := step (D+T) 1 (by rw [lie_add,hd,ht,mul_one,two_smul]; abel)
    have hm := step (D-T) (-1) (by rw [lie_sub,hd,ht,mul_neg_one,neg_smul,two_smul]; abel)
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_one] at hp
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_neg_one,inv_neg,inv_one] at hm
    simp only [D,add_zero,mul_add,mul_sub,add_mul,sub_mul,map_add,map_sub,mul_assoc] at h₀ hp hm
    change trace ℂ V (X * (U * operators A l)) = _ * trace ℂ V (X * (W * operators B l))
    linear_combination h₀ / 2 + hp / 4 + hm / 4

end Upq.Aq.Pf.WeylTensor
end
