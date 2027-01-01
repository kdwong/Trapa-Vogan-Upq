import Upq.Aq.BlockCounts

/-! # Compact and noncompact contributions to the outer shift -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n r s : ℕ} {d : UnitaryBlockDatum p q} {e : UnitaryBlockDatum r s}
  {J : Columns}

open Refinement
variable {t : Fin d.length → Fin J.length} {i : Fin J.length}

/-- The opposite row counts the noncompact roots. -/
def oppositeRow (u : Bool) (b : UnitaryBlock) : ℝ :=
  if u then b.bottomSize else b.topSize

def oppositeRank (u : Bool) (C : Column) : ℝ :=
  if u then C.s else C.r

def Sizes (d : UnitaryBlockDatum p q) (J : Columns) (t : Fin d.length → Fin J.length) : Prop :=
  ∀ (u : Bool) (i : Fin J.length),
    ∑ k ∈ univ with t k = i, oppositeRow u (d.block k) = oppositeRank u J[i]

theorem Inner.sizes (he : e.IsValid) (hi : Inner d t i e) (hr : J[i].r = r) (hs : J[i].s = s) (u : Bool) :
    ∑ k ∈ univ with t k = i, oppositeRow u (d.block k) = oppositeRank u J[i] := by
  obtain ⟨g,hg,h₁,h₂⟩ := hi
  rw [fibre hg h₁]
  have hem (j) : oppositeRow u (d.block (g j)) = oppositeRow u (e.block j) := by
    rw [(h₂ j).2]
    rfl
  simp only [hem,oppositeRank,hs,hr]
  have ht := (valid he).1
  have hb := (valid he).2.1
  rw [unordered,← Fin.univ_val_map,Multiset.map_map] at ht hb
  cases u
  · change (∑ j, ((e.block j).topSize : ℝ)) = (r:ℝ)
    exact_mod_cast ht
  change (∑ j, ((e.block j).bottomSize : ℝ)) = (s:ℝ)
  exact_mod_cast hb

/-- Twice the half-sum of noncompact roots on an outer row. -/
def rowShift (J : Columns) (u : Bool) (i : Fin J.length) : ℝ :=
  ∑ j, difference i j (oppositeRank u J[j])

theorem rowShift_total (J : Columns) (i : Fin J.length) :
    rowShift J true i + rowShift J false i = (detWeight J i : ℝ) := by
  rw [rowShift,rowShift,← sum_add_distrib,detWeight,← Layout.after,← Layout.before,
    Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [difference,oppositeRank,if_true,Bool.false_eq_true,if_false,Column.size]
  split_ifs <;> push_cast <;> ring

theorem twice_radical (d : UnitaryBlockDatum p q) (k : Fin d.length) :
    2 * d.rhoRadical k = d.noncompactShift true k + d.noncompactShift false k := by
  have aux (P : Fin d.length → Prop) [DecidablePred P] :
      (∑ j, if P j then ((d.block j).topSize : ℝ) + (d.block j).bottomSize else 0) =
      (∑ j, if P j then ((d.block j).topSize : ℝ) else 0) +
      (∑ j, if P j then ((d.block j).bottomSize : ℝ) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    split <;> simp
  rw [UnitaryBlockDatum.rhoRadical,aux (· < k),aux (k < ·)]
  simp only [UnitaryBlockDatum.noncompactShift,if_true,Bool.false_eq_true,if_false]
  ring

end Upq.Aq.Blocks
end
