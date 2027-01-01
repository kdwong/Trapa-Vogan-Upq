import Upq.Aq.InducingContents

/-! # Strict positivity of the coordinates across the three parts -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q r s m n : ℕ} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {X : Representations.{0} G.pair} {M : ℤ} {L : Multiset ℤ} {A B D U W : Blocks}

namespace Blocks

open ClassicalFPP.SectionFour

/-- On a compact determinant line each block is one position. Its
content is the determinant exponent plus the compact half-sum. -/
theorem determinant_unique {K : UnitaryPair 0 m}
    (ha : A.Labels K (DetPower.line K M)) : A = detLabels m M := by
  obtain ⟨d,⟨hd,hμ,_⟩,rfl⟩ := labels_iff.mp ha
  have hp (i) : d.block i = point (d.block i).twiceContent :=
    compact_point (valid hd) (block_mem d i)
  have ht (i) : (d.block i).topSize = 0 := by rw [hp]; rfl
  have hb (i) : (d.block i).bottomSize = 1 := by rw [hp]; rfl
  have hlen : m = d.length := by
    have h := unitaryDatum_totalSize d hd
    simpa [ht,hb] using h.symm
  have he (k : Fin d.length) :
      d.block k = point (2*(M+k.val)+1-m) := by
    obtain ⟨i,_⟩|⟨j,hj⟩ := Lowest.occupied hd k
    · exact Fin.elim0 i
    have e := DetPower.entry_line K M hμ.1 (.inr j)
    rw [entry_bottom] at e
    have hz : (d.block k).orientationOffset = 0 := by rw [hp]; rfl
    have hl : unitaryDatumLowerSize d k = k.val := by
      simp only [unitaryDatumLowerSize,ht,hb,Nat.cast_zero,Nat.cast_one,zero_add,← sum_filter]
      rw [show univ.filter (fun i ↦ i < k) = Iio k by ext; simp]
      simp [Fin.card_Iio]
    change d.lowestWeight.bottom j = _ at e
    simp [UnitaryBlockDatum.lowestWeight,hj,UnitaryBlockDatum.noncompactShift,hz,
      unitaryDatum_rhoRadical_lowerSize d hd,hl,ht,hb,UnitaryBlock.content] at e
    rw [hp]
    congr 1
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  have hn : (univ : Finset (Fin d.length)).val.map Fin.val = Multiset.range m := by
    refine Eq.trans ?_ (congrArg Multiset.range hlen.symm)
    change (univ.map (Fin.valEmbedding (n := d.length))).val = (range d.length).val
    rw [Fin.map_valEmbedding_univ,Nat.Iio_eq_range]
  rw [detLabels,string,← hn,Multiset.map_map,Multiset.map_map,unordered,← Fin.univ_val_map]
  exact Multiset.map_congr rfl (fun i _ ↦ he i)

/-- The good range inequality for every root from one part to the other. -/
def Above (A B : Blocks) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ x ∈ a.signedCoordinateList, ∀ y ∈ b.signedCoordinateList, y < x

private theorem point_entry {t : ℤ} {x : ℝ} (hx : x ∈ (point t).signedCoordinateList) :
    x = (t:ℝ)/2 := by
  simpa [point,UnitaryBlock.signedCoordinateList,UnitaryBlock.content] using hx

private theorem point_form {S : Multiset ℤ} {u : UnitaryBlock} (hu : u ∈ S.map point)
    {x : ℝ} (hx : x ∈ u.signedCoordinateList) : ∃ t ∈ S, x = (t:ℝ)/2 := by
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hu
  exact ⟨t,ht,point_entry hx⟩

theorem three_ranges (hd : D.Coordinates (p+q) L) (hg : Gaps (p+q) M L)
    (hu : (detLabels m M).restore (↑(p+q+m : ℕ)) = U)
    (hw : (detLabels m (-M)).restore (-(↑(p+q+m : ℕ))) = W) :
    U.Above D ∧ D.Above W ∧ U.Above W := by
  rw [← hu,← hw,restore_first,restore_last]
  refine ⟨?_,?_,?_⟩ <;> intro a ha b hb x hx y hy
  · obtain ⟨t,ht,rfl⟩ := point_form ha hx
    obtain ⟨i,hi,rfl⟩ := hd.mem hb hy
    obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp ht
    have h : 2*i+1-((p+q:ℕ):ℤ) < 2*k+1-((p+q+2*m:ℕ):ℤ) := by
      have := mem_string.mp hk
      have := hg.2 i hi
      omega
    have h' := (Int.cast_lt (R := ℝ)).mpr h
    push_cast at h' ⊢
    linarith
  · obtain ⟨i,hi,rfl⟩ := hd.mem ha hx
    obtain ⟨t,ht,rfl⟩ := point_form hb hy
    obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp ht
    have h : 2*k+1-((p+q+2*m:ℕ):ℤ) < 2*i+1-((p+q:ℕ):ℤ) := by
      have := mem_string.mp hk
      have := hg.2 i hi
      omega
    have h' := (Int.cast_lt (R := ℝ)).mpr h
    push_cast at h' ⊢
    linarith
  obtain ⟨t,ht,rfl⟩ := point_form ha hx
  obtain ⟨u,hu,rfl⟩ := point_form hb hy
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr (outer_bounds hg.1 t ht u hu)) (by norm_num)

end Blocks
end Upq.Aq

end
