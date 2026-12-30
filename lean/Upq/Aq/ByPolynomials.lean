import Upq.Aq.FarColumn

/-! # Retaining the prescribed strings when one column changes -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {A : Order q}
variable {I J K : Columns} {c d e f : Column}
variable {t : ℤ}
variable {U V : Columns}
variable {x : Band} {L N : List Band} {u : Angular.Row}

theorem retain (hs : ∀ y ∈ L, y ≠ c.band)
    (h : ∀ y ∈ L, y ∈ bands (U ++ c :: V)) (f : Column) :
    ∀ y ∈ f.band :: L, y ∈ bands (U ++ f :: V) := by
  intro y hy
  rw [bands_append,bands_cons,List.mem_append,List.mem_cons]
  rcases List.mem_cons.mp hy with rfl|hy
  · exact .inr (.inl rfl)
  have he := h y hy
  rw [bands_append,bands_cons,List.mem_append,List.mem_cons] at he
  exact he.imp id fun hh ↦ .inr (hh.resolve_left (hs y hy))

theorem decrease (h : c.band = x.up) :
    ∃ d : Column, d.band = x ∧ c = d.shift 1 := by
  refine ⟨c.shift (-1),Band.ext ?_ ?_,by rw [Column.shift_shift,neg_add_cancel,Column.shift_zero]⟩
  · have hl : c.low = x.lo+1 := congrArg Band.lo h
    change (c.shift (-1)).low = _
    rw [Column.shift_low,hl]
    omega
  have hh : c.high = x.hi+1 := congrArg Band.hi h
  change (c.shift (-1)).high = _
  rw [Column.shift_high,hh]
  omega

theorem Encoded.back (hu : Uniform) (hr : ColumnRuns) (hb : Balance)
    (h : Encoded S (x.up :: L)) (hm : Step D x.lo x.hi S) (hp : Opposition.positive S)
    (hs : Reverse S x.up) (hne : ∀ y ∈ L, y ≠ x.up) : Encoded D (x :: L) := by
  obtain ⟨I,hg,hI⟩ := h
  obtain ⟨U,c,V,hc,hR,hg',hk,hv⟩ :=
    bottom_placement hr hb hg (hI _ (List.mem_cons_self ..)) hs hp
  obtain ⟨d,rfl,rfl⟩ := decrease hc
  have hl (y) (hy : y ∈ L) := hR.perm.mem_iff.mp (hI y (List.mem_cons_of_mem _ hy))
  have hv' (i) (hi : i ∈ V) : i.high ≤ d.high := by
    have := hv _ hi
    rw [Column.shift_high] at this
    omega
  refine ⟨_,hk.back hu hg' hv' hm hp hs.1,retain ?_ hl d⟩
  rwa [Column.up]

def first (t : ℤ) : Column := ⟨1,0,t,by decide⟩
def foot (t : ℤ) : Column := ⟨0,1,t,by decide⟩

def extend (c : Column) : Column := ⟨c.r,c.s+1,c.low-1,by omega⟩

theorem extend_band (c : Column) : (extend c).band = c.band.grow := by
  refine Band.ext rfl ?_
  simp [extend,Column.band,Band.grow,Column.high,Column.size]
  omega

theorem foot_band (t : ℤ) : (foot t).band = Band.point t := by
  simp [foot,Column.band,Band.point,Column.high,Column.size]

/-- The two possibilities in the insertion of a greatest endpoint.
The first includes the case of a loop at that endpoint. -/
inductive AddFoot : ℤ → Columns → Column → Prop where
  | point (t : ℤ) : AddFoot t [] (foot t)
  | more (c : Column) : AddFoot (c.low-1) [c] (extend c)

def Corner : Prop :=
  ∀ {D : Rows} {u : Angular.Row} {U V I : Columns} {c : Column},
    Extreme u D → AddFoot u.v I c → Gives D (U ++ I ++ V) →
      (∀ i ∈ U, u.v < i.low) → (∀ i ∈ V, i.high ≤ c.high) →
      excess U = (lower I:ℤ) → Gives (u ::ₘ D) (first u.u :: (U ++ c :: V))

/-! ## Reduction to the compact polynomial and its monomials -/

theorem Gives.bounds (h : Gives D I) (he : Extreme u D) (i : Column) (hi : i ∈ I) :
    i.high ≤ u.u := by
  have hh := subset_entries hi (Column.mem_entries.mpr ⟨i.le_high,le_rfl⟩)
  rw [h.labels,endpoints,Multiset.mem_add] at hh
  rcases hh with hh|hh
  · obtain ⟨v,hv,e⟩ := Multiset.mem_map.mp hh
    exact e.symm.trans_le (he.1 _ hv)
  · obtain ⟨v,hv,e⟩ := Multiset.mem_map.mp hh
    exact e.symm.trans_le (v.valid.trans (he.1 _ hv))

theorem Encoded.point (hc : Corner) (he : Extreme u D)
    (hg : Gives D (U ++ V)) (hs : ∀ y ∈ L, y ∈ bands (U ++ V))
    (hu : ∀ i ∈ U, u.v < i.low) (hv : ∀ i ∈ V, i.high ≤ u.v) (hb : excess U = 0) :
    Encoded (u ::ₘ D) (Band.point u.v :: L) := by
  have hf (i) (hi : i ∈ V) : i.high ≤ (foot u.v).high := by
    simpa [foot,Column.high,Column.size] using hv i hi
  have hg' := hc he (AddFoot.point u.v) (U := U) (V := V)
    (by simpa using hg) hu hf (by simpa using hb)
  refine ⟨_,hg',?_⟩
  intro y hy
  rw [bands_cons,bands_append,bands_cons,foot_band]
  apply List.mem_cons_of_mem
  rcases List.mem_cons.mp hy with rfl|hy
  · simp
  have hm := hs _ hy
  simp only [List.mem_append,bands_append,List.mem_cons] at hm ⊢
  exact hm.imp id Or.inr

theorem Encoded.more (hc : Corner) (hs : Separates) (h : Encoded D (x :: L))
    (he : Extreme u D) (hl : x.lo = u.v+1) (ha : Across D x.lo x.hi)
    (hne : ∀ d ∈ L, d ≠ x) : Encoded (u ::ₘ D) (x.grow :: L) := by
  obtain ⟨I,hg,hf,hh⟩ := h.sorted
  obtain ⟨U,c,V,rfl,rfl⟩ := split_band (hh x (by simp))
  have hk := hs hg hf ha
  change c.low = u.v+1 at hl
  have ha' : AddFoot u.v [c] (extend c) := by
    rw [show u.v = c.low-1 by omega]
    exact AddFoot.more _
  have hu (i) (hi : i ∈ U) : u.v < i.low := by have := hk.above i hi; omega
  have hv (i) (hi : i ∈ V) : i.high ≤ (extend c).high :=
    (hk.below i hi).trans_eq (congrArg Band.hi (extend_band c)).symm
  have hg' := hc he ha' (U := U) (V := V) (by simpa) hu hv (by simpa using hk.balance)
  refine ⟨_,hg',?_⟩
  rw [← extend_band]
  intro y hy
  exact List.mem_cons_of_mem _ (retain hne (fun i hi ↦ hh _ (List.mem_cons_of_mem _ hi)) _ y hy)

/-- Statements about the character polynomial used in the proof.
The invariant-space and column calculations above are independent
of the choice of expansion of this polynomial. -/
structure PolynomialResults : Prop where
  uniform : Uniform
  runs : ColumnRuns
  balance : Balance
  counts : PrefixCounts
  insert : Corner
  empty : Gives 0 []
  dual : ∀ {D : Rows} {x : Band}, Encoded (Angular.dual D) [x.flip] → Encoded D [x]

theorem PolynomialResults.encode (P : PolynomialResults) (h : Design D L) : Encoded D L := by
  induction h with
  | empty => exact ⟨[],P.empty,by simp⟩
  | forget _ h ih =>
    obtain ⟨I,hg,hl⟩ := ih
    exact ⟨I,hg,fun _ hi ↦ hl _ (h _ hi)⟩
  | reflect _ ih => exact P.dual ih
  | loop he hu _ ih =>
    obtain ⟨I,hg,hs⟩ := ih
    have hi := Encoded.point P.insert (U := []) (V := I) he hg hs
      (by simp) (by rw [hu]; exact hg.bounds he) (by simp)
    obtain ⟨J,hJ,hj⟩ := hi
    exact ⟨_,hJ,fun _ hy ↦ hj _ (List.mem_cons_of_mem _ hy)⟩
  | point he _ hg _ ih =>
    obtain ⟨I,hI,hf,hh⟩ := ih.sorted
    obtain ⟨U,V,rfl,hu,hv,hb⟩ := gap_cut P.counts hI hf hg
    exact Encoded.point P.insert he hI hh (fun i hi ↦ by have := hu i hi; omega)
      (fun i hi ↦ by have := hv i hi; omega) hb
  | extend he _ hl ha hn _ ih =>
    exact ih.more P.insert (separation P.runs P.balance) he hl ha hn
  | back _ _ hm hp hs hn _ ih => exact ih.back P.uniform P.runs P.balance hm hp hs hn
  | top hf hs _ ih => exact ih.far P.counts hf hs

theorem by_polynomials (P : PolynomialResults) (G : UnitaryPair p q) :
    G.Theorem13 := by_columns (at_rank (separation P.runs P.balance) P.encode) G

end Upq.Aq

end
