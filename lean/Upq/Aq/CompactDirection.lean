import Upq.Aq.CompactVolume
import Upq.Aq.CompactInduced

/-! # The positive weights on the compact tangent quotient -/

noncomputable section
open ClassicalFPP ClassicalFPP.LieCochain Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Parabolic
open Rows
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q} (P : Parabolic G J)
local notation "𝓘" => Fin (p+q)

theorem trace_roots (d : 𝓘 → ℂ) :
    P.compactTrace d = ∑ a : 𝓘 × 𝓘,
      if P.layout.compactRoot a.1 a.2 then d a.1 - d a.2 else 0 := by
  rw [← sum_filter]
  exact (sum_subtype (p := fun a : 𝓘 × 𝓘 ↦ P.layout.compactRoot a.1 a.2)
    _ (fun x ↦ by simp) (fun x ↦ d x.1 - d x.2)).symm

def compactDiff (a : 𝓘 × 𝓘) : ℂ :=
  if a.1.val < p ↔ a.2.val < p then P.diff a else 0

theorem compactDiff_pos (a : 𝓘 × 𝓘) :
    0 < (P.compactDiff a).re ↔ P.layout.compactRoot a.1 a.2 := by
  unfold compactDiff Layout.compactRoot
  split <;> simp_all only [diff_pos,true_and,false_and,Complex.zero_re,lt_self_iff_false]

theorem compactDiff_card :
    (univ.filter (fun a ↦ 0 < (P.compactDiff a).re)).card = P.N.degree := by
  rw [P.degree_card]
  exact (Fintype.card_of_subtype _ (fun a ↦
    (mem_filter.trans (and_iff_right (mem_univ a))).trans (P.compactDiff_pos a))).symm

theorem compactDiff_sum :
    (P.compactTrace (P.weights slope)).re = ∑ a, max 0 (P.compactDiff a).re := by
  rw [P.trace_roots,Complex.re_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : P.layout.compactRoot a.1 a.2
  · rw [if_pos h,max_eq_right ((P.compactDiff_pos a).mpr h).le,compactDiff,if_pos h.1]
    rfl
  rw [if_neg h,Complex.zero_re,max_eq_left (le_of_not_gt ((P.compactDiff_pos a).not.mpr h))]

private theorem cross {i j : 𝓘} (h : ¬(i.val < p ↔ j.val < p)) :
    P.compactQuotient (Matrix.stdBasis ℂ (𝓘) (𝓘) (i,j)) = 0 := by
  rw [Matrix.stdBasis_eq_single]
  have he : Rows.unit G i j = 0 := by
    apply Subtype.ext
    apply G.coords.lie.injective
    change G.coords.lie (Rows.unit G i j).val = G.coords.lie 0
    rw [Rows.unit_single,if_neg h,Matrix.single_zero,map_zero]
  exact (congrArg P.compactLevi.toSubmodule.mkQ he).trans (map_zero _)

theorem compactDiff_weight (a : 𝓘 × 𝓘) :
    quotientAdjointLieHom P.compactLevi (P.central slope)
      (P.compactQuotient (Matrix.stdBasis ℂ (𝓘) (𝓘) a)) =
      P.compactDiff a • P.compactQuotient (Matrix.stdBasis ℂ (𝓘) (𝓘) a) := by
  rcases a with ⟨i,j⟩
  rw [P.quotient_weight,compactDiff]
  split
  · rfl
  next h => rw [P.cross h,smul_zero,smul_zero]

theorem compactDiff_killed (a : 𝓘 × 𝓘) (hz : (P.compactDiff a).re = 0) :
    P.compactQuotient (Matrix.stdBasis ℂ (𝓘) (𝓘) a) = 0 := by
  rcases a with ⟨i,j⟩
  unfold compactDiff at hz
  split at hz
  · rw [Matrix.stdBasis_eq_single]
    exact P.killed _ _ hz
  next h => exact P.cross h

end Upq.Aq.Parabolic
end
