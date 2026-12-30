import Upq.DetImage
import Upq.MixedComparison

/-! # Direct mixed comparison with the smaller dual list -/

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

theorem compare_shift (X : SignedMap A Y.σ Y.u Y.v) (hb : B.Presents D)
    (hm : M.Rational) (hp : Opposition.positive D)
    (hP : B.PolyNonnegative (Y.S.oldDual M) z)
    (ha : 0 ≤ z-(a-b)) (hh : (n:ℝ) < h) (he : h-n = z+a+g)
    (s : ℝ) (hs : 0 < s) (hx : A.Generated M.paired x)
    (hz : B.H (M.paired.subrank Y.S.old)
      (X.f M.paired (A.P M.contragredient z (coupling M h (A.QQ M (a+1) x)) +
        (s:ℂ) • A.QQ M (a+1) x)) = 0) :
    B.H (M.paired.subrank Y.S.old) (X.f M.paired (A.QQ M (a+1) x)) = 0 := by
  have hv := hm.contragredient.defining
  have hw := QQ_weight hm hx.weight ((a:ℝ)+1)
  rw [map_add,map_smul,X.polynomial hm.contragredient _ (coupling_weight hw h),
    X.natural hv hv _ (coupling_eqv (L := M) h)] at hz
  exact Y.mixed_shift hb hm hp hP ha hh he s hs (X.weight hv _ hw)
    (Y.generated_old X hm hx) (Y.coupled_highest X hm hx _ _) hz

include Y in
theorem mixed_sign {R : Rows} (ha : A.Presents R) (hb : B.Presents D)
    (hm : M.Rational) (hp : Opposition.positive D) (hP : B.PolyNonnegative (Y.S.oldDual M) z)
    (hq : Opposition.polynomial (dual R) (a+1))
    (hα : 0 ≤ z-(a-b)) (hβ : 0 < z+a+g) :
    A.mixedSign M z ((a:ℝ)+1) := by
  obtain ⟨X⟩ := signed_map ha Y.endpoints Y.σ
  have hcard : g+n = m := by simpa using Fintype.card_congr Y.S.e
  have hc : (g:ℝ)+n = m := by exact_mod_cast hcard
  rw [← Int.cast_one (R := ℝ),← Int.cast_add]
  refine mixed_comparison ha hm hq z
    (B.H (M.paired.subrank Y.S.old) ∘ₗ X.f M.paired) ?_ ?_
  · intro w hw he
    exact (Y.kernel X hb).radical ha hm.contragredient.defining hw.weight ⟨hw,he⟩
  intro s hs w hw he
  push_cast at he ⊢
  exact Y.compare_shift X hb hm hp hP hα
    (h := m+((a:ℝ)+1)+z-1) (by linarith) (by linarith) s hs hw he

end DetOrder
end Upq.Angular.Order
