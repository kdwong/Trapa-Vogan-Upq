import Upq.Aq.BlockRadical

/-! # Integrality and existence of the ordered unitary datum -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
open Pf
variable {p q m n : ℕ} {D E : Blocks} {d : UnitaryBlockDatum p q}

theorem content_strict (hd : d.IsValid) :
    StrictMono (fun k ↦ (d.block k).twiceContent) := by
  intro i j h
  have H := hd.2.1 h
  simp only [UnitaryBlock.content,div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    Int.cast_lt] at H
  exact H

theorem block_index {b : UnitaryBlock} (h : b ∈ unordered d) : ∃ k, d.block k = b :=
  List.mem_ofFn.mp (Multiset.mem_coe.mp h)

theorem block_mem (d : UnitaryBlockDatum p q) (k : Fin d.length) :
    d.block k ∈ unordered d := Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k,rfl⟩)

theorem levi_integral (hd : (unordered d).Valid p q)
    (h : StrictMono (fun j ↦ (d.block j).content)) (k : Fin d.length) :
    (∃ u : ℤ, d.leviContent k + (d.block k).orientationOffset = u) ∧
    (∃ v : ℤ, d.leviContent k - (d.block k).orientationOffset = v) := by
  obtain ⟨a,ha⟩ := radical_size hd h k
  obtain ⟨hv,hp⟩ := hd.2.2.2 _ (block_mem d k)
  let c := (d.block k).twiceContent - (unordered d).radical (d.block k).twiceContent
  have he : (c + unitaryOrientationStep (d.block k)) % 2 = 0 := by
    have hz := hv.2.1
    unfold c
    cases e : (d.block k).shape <;>
      simp only [e,unitaryOrientationStep,reduceCtorEq,if_true,if_false] at hp hz ⊢ <;> omega
  obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero he
  have eq : (c:ℝ) + 2*(d.block k).orientationOffset = 2*u := by
    rw [← unitaryOrientationStep_cast]
    exact_mod_cast hu
  rw [leviContent_eq h]
  change (∃ u : ℤ, (c:ℝ)/2 + _ = u) ∧ (∃ v : ℤ, (c:ℝ)/2 - _ = v)
  refine ⟨⟨u,by linarith⟩,⟨u-unitaryOrientationStep (d.block k),?_⟩⟩
  rw [Int.cast_sub u,unitaryOrientationStep_cast]
  linarith

theorem shift_integral (d : UnitaryBlockDatum p q) (row : Bool) (k : Fin d.length) :
    ∃ z : ℤ, d.noncompactShift row k = z := by
  let size := fun j ↦ if row then (d.block j).bottomSize else (d.block j).topSize
  refine ⟨(∑ j, if j < k then (size j : ℤ) else 0) - ∑ j, if k < j then (size j : ℤ) else 0,?_⟩
  simp [UnitaryBlockDatum.noncompactShift,size]

/-- The unordered validity conditions suffice for an actual ordered
datum, including dominance of its prescribed lowest compact weight. -/
theorem Valid.ordered (hd : D.Valid p q) :
    ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ unordered d = D := by
  obtain ⟨d,rfl,hs,ht,hb,mt,mb⟩ := has_rows hd
  have hv := fun k ↦ (hd.2.2.2 _ (block_mem d k)).1
  refine ⟨d,⟨hv,hs,ht,hb,mt,mb,unitaryDatum_lowest_dominant_of_integral
    d hv hs ht hb mt mb ?_ ?_⟩,rfl⟩
  · intro i
    obtain ⟨u,hu⟩ := (levi_integral hd hs (d.topBlock i)).1
    obtain ⟨v,hv⟩ := shift_integral d true (d.topBlock i)
    exact ⟨u+v,(congrArg₂ (· + ·) hu hv).trans (Int.cast_add _ _).symm⟩
  intro j
  obtain ⟨u,hu⟩ := (levi_integral hd hs (d.bottomBlock j)).2
  obtain ⟨v,hv⟩ := shift_integral d false (d.bottomBlock j)
  exact ⟨u+v,(congrArg₂ (· + ·) hu hv).trans (Int.cast_add _ _).symm⟩

end Upq.Aq.Blocks
end
