import Upq.Aq.BlockRows

/-! # The shift of each row of the lowest compact weight -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n r s : ℕ} {d : UnitaryBlockDatum p q} {e : UnitaryBlockDatum r s}
  {J : Columns}

open Refinement Pf
variable {t : Fin d.length → Fin J.length} {i : Fin J.length} {g : Fin e.length → Fin d.length}

theorem Inner.shift (ho : Antitone t) (hs : Sizes d J t) (hg : StrictMono g)
    (hi : ∀ k, (∃ j, g j = k) ↔ t k = i)
    (hb : ∀ j, e.block j = {d.block (g j) with twiceContent := (e.block j).twiceContent})
    (u : Bool) (k : Fin e.length) :
    d.noncompactShift u (g k) = e.noncompactShift u k + rowShift J u i := by
  have h (j) : oppositeRow u (d.block (g j)) = oppositeRow u (e.block j) := by rw [hb]; rfl
  have hc := Refinement.split hg hi ho (fun j ↦ oppositeRow u (d.block j))
    (fun j ↦ oppositeRank u J[j]) (hs u) k
  simp only [h] at hc
  cases u <;> simpa only [UnitaryBlockDatum.noncompactShift,rowShift,difference,
    sum_sub_distrib,oppositeRow,Bool.false_eq_true,if_true,if_false] using hc

/-- The half-sum subtracted from the ambient contents is that of the
outer nilradical. The normalized inducing characters then agree. -/
theorem Inner.contents (ho : Antitone t) (hs : Sizes d J t) (hg : StrictMono g)
    (hi : ∀ k, (∃ j, g j = k) ↔ t k = i)
    (hb : ∀ j, e.block j = {d.block (g j) with twiceContent := (e.block j).twiceContent})
    (hl : ∀ j, e.leviContent j = d.leviContent (g j)) (k : Fin e.length) :
    (d.block (g k)).twiceContent = (e.block k).twiceContent + detWeight J i := by
  have hc := hl k
  rw [UnitaryBlockDatum.leviContent,UnitaryBlockDatum.leviContent,
    UnitaryBlock.content,UnitaryBlock.content] at hc
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add]
  linarith [twice_radical d (g k),twice_radical e k,rowShift_total J i,
    Inner.shift ho hs hg hi hb true k,Inner.shift ho hs hg hi hb false k]

theorem Inner.axes {u v : ℕ} {T : Fin m → Fin n} {j : Fin n} {b : Fin u → Fin m}
    {c : Fin v → Fin r} {f : Fin r → Fin m} (hf : StrictMono f)
    (hr : ∀ k, (∃ l, f l = k) ↔ T k = j)
    (he : ∀ k, (univ.filter fun x ↦ b x = f k).card = (univ.filter fun x ↦ c x = k).card) :
    ∃ e : Fin v ≃ {x // T (b x) = j}, ∀ x, b (e x).val = f (c x) := by
  apply Angular.match_entries (f := f ∘ c) (g := fun x : {x // T (b x) = j} ↦ b x.val)
  have h : enum (fun x : {x // T (b x) = j} ↦ b x.val) =
      (enum b).filter (fun k ↦ T k = j) := by
    rw [enum,enum,Multiset.filter_map,← filter_val,← univ_val_map_subtype_val,Multiset.map_map]
    rfl
  change enum (f ∘ c) = _
  refine Eq.trans ?_ h.symm
  apply Multiset.ext.mpr
  intro k
  rw [Multiset.count_filter]
  by_cases hj : T k = j
  · rw [if_pos hj]
    obtain ⟨l,rfl⟩ := (hr _).mpr hj
    rw [enum_count,enum_count,Fintype.card_subtype,Fintype.card_subtype,he]
    simp only [Function.comp_apply,hf.injective.eq_iff]
  rw [if_neg hj,Multiset.count_eq_zero]
  exact fun e ↦ hj ((hr k).mp (by obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp e; exact ⟨c a,ha⟩))

end Upq.Aq.Blocks
end
