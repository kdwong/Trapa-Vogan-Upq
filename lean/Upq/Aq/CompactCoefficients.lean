import Upq.Aq.CompactDirection
import Upq.Aq.BlockRows

/-! # Determinant weights on the two compact rows -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical TensorProduct
namespace Upq.Aq
open Blocks Rows
variable {p q n : ℕ} {J : Columns} {G : UnitaryPair p q} (P : Parabolic G J)

private theorem row_trace (v : Fin n → Fin J.length) (d : Fin n → ℂ) (b : Bool)
    (hc : ∀ i, ((univ.filter (fun j ↦ v j = i)).card : ℝ) = oppositeRank b J[i]) :
    (∑ i, ∑ j, if v i < v j then d i - d j else 0) =
      ∑ i, (rowShift J b (v i) : ℂ) * d i := by
  have h (i j) : (if v i < v j then d i - d j else 0) =
      (if v i < v j then d i else 0) - (if v i < v j then d j else 0) := by split <;> simp
  simp only [h,sum_sub_distrib]
  rw [sum_comm (f := fun i j ↦ if v i < v j then d j else 0),← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← sub_mul,Layout.fiber_card v (fun j ↦ v i < j),Layout.fiber_card v (fun j ↦ j < v i)]
  congr 1
  rw [rowShift,Complex.ofReal_sum,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Refinement.difference,← hc]
  split_ifs <;> push_cast <;> ring

namespace Parabolic
local notation "𝓘" => Fin (p+q)

def noncompactWeight (i : 𝓘) : ℝ :=
  rowShift J (decide (i.val < p)) (P.layout.block i)

theorem compactTrace_rows (d : 𝓘 → ℂ) :
    P.compactTrace d = ∑ i, (rowShift J (!(decide (i.val < p))) (P.layout.block i) : ℂ) * d i := by
  have ht (i) : ((univ.filter (fun j ↦ P.layout.top j = i)).card : ℝ) = oppositeRank false J[i] := by
    rw [P.layout.top_count]; rfl
  have hb (i) : ((univ.filter (fun j ↦ P.layout.bot j = i)).card : ℝ) = oppositeRank true J[i] := by
    rw [P.layout.bot_count]; rfl
  have hsum (f : 𝓘 → ℂ) : ∑ i, f i = ∑ i, f (first q i) + ∑ j, f (second p j) := by
    rw [← Equiv.sum_comp finSumFinEquiv f,Fintype.sum_sum_type]
  rw [P.trace_roots,Fintype.sum_prod_type]
  simp_rw [hsum]
  simp only [Layout.compactRoot,first_lt,not_lt.mpr (le_second _),true_iff,iff_true,
    true_and,false_and,if_false,sum_const_zero,add_zero,zero_add,decide_true,decide_false,
    Bool.not_true,Bool.not_false]
  simpa only [Layout.block,first,second,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply] using congrArg₂ (· + ·) (row_trace P.layout.top (d ∘ first q) false ht)
      (row_trace P.layout.bot (d ∘ second p) true hb)

theorem compact_plus_noncompact (x : P.compactLevi) :
    P.compactTrace (G.coords.lie x.val.val).diag +
      (∑ i, (P.noncompactWeight i : ℂ) * G.coords.lie x.val.val i i) =
        P.N.determinant.differential (P.into (P.inLevi x)) := by
  rw [P.compactTrace_rows,P.determinant,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply,← add_mul,← Complex.ofReal_add,noncompactWeight]
  cases decide (i.val < p) <;> simp only [Bool.not_true,Bool.not_false]
  · rw [rowShift_total,Complex.ofReal_intCast]; rfl
  rw [add_comm,rowShift_total,Complex.ofReal_intCast]; rfl

end Parabolic
end Upq.Aq
end
