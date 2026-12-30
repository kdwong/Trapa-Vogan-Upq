import Upq.CoupledShift
import Upq.DetKernel

/-! # The coupled operator on the two summands of the determinant block -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace DetOrder
variable (Y : DetOrder A B g a b)
variable {x : M.paired.V} {z h : ℝ}

theorem mixed_shift (hb : B.Presents D) (hm : M.Rational) (hp : Opposition.positive D)
    (hP : B.PolyNonnegative (Y.S.oldDual M) z)
    (ha : 0 ≤ z-(a-b)) (hh : (n:ℝ) < h) (he : h-n = z+a+g)
    (s : ℝ) (hs : 0 < s) (hx : x ∈ M.paired.weight A.γ)
    (ht : Y.S.oldIndex M x)
    (hk : (A.reorder Y.σ).blockHighest g M.paired (coupling M h x))
    (hz : B.H (M.paired.subrank Y.S.old)
      ((A.reorder Y.σ).oriented M.contragredient Y.u Y.v z (coupling M h x) + (s:ℂ) • x) = 0) :
    B.H (M.paired.subrank Y.S.old) x = 0 := by
  rw [Y.S.H_zero hm.contragredient] at hz ⊢
  obtain ⟨h₁,h₂⟩ := hz
  have hf : 0 ≤ (z-(a-b))*((z+a+g)*h) :=
    mul_nonneg ha (mul_nonneg (by rw [← he]; exact sub_nonneg.mpr hh.le)
      (le_trans (by positivity) hh.le))
  have hm' := Y.matrix hm.contragredient (coupling_weight hx h) hk z
  rw [map_add,map_smul,hm'.1,Y.S.cancel_head ht h _ he] at h₁
  rw [map_add,map_smul,hm'.2,Y.S.cancel_head ht h _ he,Y.S.couple_tail ht] at h₂
  exact Y.S.coupled_shift hm hb hp hP hh hf hs (Y.S.tail_old ht)
    (Y.S.wt_defining (M := M.contragredient) hx).2 h₁ h₂

end DetOrder
end Upq.Angular.Order
