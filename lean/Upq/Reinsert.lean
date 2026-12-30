import Upq.DetShift
import Upq.RestrictFaces
import Upq.MixedConclusion

/-! # Lemma 17.1. Reinsertion of a shifted portion of an angular block -/

noncomputable section
open LinearMap
namespace Upq.Angular.Opposition

theorem reinsert {mixed} : (signs mixed).Reinsert := by
  intro D a b w g _ hab hp hp' hP m A ha M hm
  obtain ⟨B,hb⟩ := presentation (dual D)
  obtain ⟨Y⟩ := Order.det_order ha hb
  obtain ⟨X⟩ := Order.signed_map ha Y.endpoints Y.σ
  have hh : 0 ≤ (((1-w : ℤ) : ℝ)-(a-b))*(((1-w : ℤ) : ℝ)+a+g) := by
    push_cast
    convert (show (0:ℝ) ≤ (b+1-a-w)*(a+(g:ℝ)+1-w) by exact_mod_cast hab) using 1
    ring
  refine Order.generated_comparison ha hm _ ((dual_positive _ |>.mpr hp') A ha _ hm.defining)
    (B.H (M.defining.subrank Y.S.old) * X.f M.defining) ?_ ?_
  · intro v hv he
    exact (Y.kernel X hb).radical ha hm.defining hv.weight ⟨hv,he⟩
  · intro s hs v hv he
    rw [Module.End.mul_apply,map_add,map_smul,X.polynomial hm _ hv.weight] at he
    exact Y.old_shift hb hm ((dual_positive D).mpr hp) hh
      (hP B hb _ (hm.subrank Y.S.inj_old)) s hs (X.weight hm.defining v hv.weight)
      (X.generated_highest Y.endpoints Y.successive Y.ordered hv) he

end Upq.Angular.Opposition
