import ClassicalFPP.UnitaryBlockData
import ClassicalFPP.SectionFourFoldedWeight
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! The actual compact row changes under reversal of an oriented
unitary parallelogram block. -/

noncomputable section
open scoped Classical BigOperators

set_option maxHeartbeats 700000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

theorem unitaryBlock_reversed_orientation (b : UnitaryBlock) :
    b.reversed.orientationOffset = -b.orientationOffset := by
  cases h : b.shape <;> simp [UnitaryBlock.reversed, UnitaryBlock.orientationOffset, h]

theorem unitaryBlock_reversed_twice (b : UnitaryBlock) : b.reversed.reversed = b := by
  cases b with
  | mk t s c sh e => cases sh <;> rfl

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (k : Fin d.length)

theorem unitaryDatum_reversed_topSize (j : Fin d.length) :
    ((d.reversed k).block j).topSize = (d.block j).topSize := by
  by_cases h : j = k <;> simp [UnitaryBlockDatum.reversed, UnitaryBlock.reversed, h]

theorem unitaryDatum_reversed_bottomSize (j : Fin d.length) :
    ((d.reversed k).block j).bottomSize = (d.block j).bottomSize := by
  by_cases h : j = k <;> simp [UnitaryBlockDatum.reversed, UnitaryBlock.reversed, h]

theorem unitaryDatum_reversed_content (j : Fin d.length) :
    ((d.reversed k).block j).content = (d.block j).content := by
  by_cases h : j = k <;> simp [UnitaryBlockDatum.reversed, UnitaryBlock.reversed, UnitaryBlock.content, h]

theorem unitaryDatum_reversed_rhoRadical (j : Fin d.length) :
    (d.reversed k).rhoRadical j = d.rhoRadical j := by
  simp only [UnitaryBlockDatum.rhoRadical, unitaryDatum_reversed_topSize,
    unitaryDatum_reversed_bottomSize]
  rfl

theorem unitaryDatum_reversed_noncompactShift (top : Bool) (j : Fin d.length) :
    (d.reversed k).noncompactShift top j = d.noncompactShift top j := by
  simp only [UnitaryBlockDatum.noncompactShift, unitaryDatum_reversed_topSize,
    unitaryDatum_reversed_bottomSize]
  rfl

/-- Reversal changes only the orientation term in the original top row. -/
theorem unitaryDatum_reversed_lowest_top (i : Fin p) :
    (d.reversed k).lowestWeight.top i = d.lowestWeight.top i -
      if d.topBlock i = k then 2 * (d.block k).orientationOffset else 0 := by
  change ((d.reversed k).block (d.topBlock i)).content -
    (d.reversed k).rhoRadical (d.topBlock i) +
    ((d.reversed k).block (d.topBlock i)).orientationOffset +
    (d.reversed k).noncompactShift true (d.topBlock i) = _
  rw [unitaryDatum_reversed_rhoRadical, unitaryDatum_reversed_noncompactShift,
    unitaryDatum_reversed_content]
  change (d.block (d.topBlock i)).content - d.rhoRadical (d.topBlock i) +
    (if d.topBlock i = k then (d.block (d.topBlock i)).reversed else d.block (d.topBlock i)).orientationOffset +
    d.noncompactShift true (d.topBlock i) = _
  simp only [UnitaryBlockDatum.lowestWeight]
  by_cases h : d.topBlock i = k
  · simp only [h, if_true, unitaryBlock_reversed_orientation]
    ring
  · simp only [h, if_false, sub_zero]

/-- The bottom-row change has the opposite sign. -/
theorem unitaryDatum_reversed_lowest_bottom (j : Fin q) :
    (d.reversed k).lowestWeight.bottom j = d.lowestWeight.bottom j +
      if d.bottomBlock j = k then 2 * (d.block k).orientationOffset else 0 := by
  change ((d.reversed k).block (d.bottomBlock j)).content -
    (d.reversed k).rhoRadical (d.bottomBlock j) -
    ((d.reversed k).block (d.bottomBlock j)).orientationOffset +
    (d.reversed k).noncompactShift false (d.bottomBlock j) = _
  rw [unitaryDatum_reversed_rhoRadical, unitaryDatum_reversed_noncompactShift,
    unitaryDatum_reversed_content]
  change (d.block (d.bottomBlock j)).content - d.rhoRadical (d.bottomBlock j) -
    (if d.bottomBlock j = k then (d.block (d.bottomBlock j)).reversed else d.block (d.bottomBlock j)).orientationOffset +
    d.noncompactShift false (d.bottomBlock j) = _
  simp only [UnitaryBlockDatum.lowestWeight]
  by_cases h : d.bottomBlock j = k
  · simp only [h, if_true, unitaryBlock_reversed_orientation]
    ring
  · simp only [h, if_false, add_zero]

private theorem fiber_card_sum {N M : ℕ} (f : Fin N → Fin M) (P : Fin M → Prop)
    [DecidablePred P] :
    (∑ a : Fin M, if P a then ((Finset.univ.filter (fun i ↦ f i = a)).card : ℝ) else 0) =
      ((Finset.univ.filter (fun i ↦ P (f i))).card : ℝ) := by
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  calc
    _ = ∑ a : Fin M, ∑ i : Fin N, if f i = a then (if P a then (1 : ℝ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with ha
      · rfl
      · simp only [ite_self, Finset.sum_const_zero]
    _ = ∑ i : Fin N, ∑ a : Fin M, if f i = a then (if P a then (1 : ℝ) else 0) else 0 :=
      Finset.sum_comm
    _ = _ := by simp

/-- In a decreasing assignment to blocks, the increasing enumeration of
one block begins immediately after all strictly larger blocks. -/
private theorem antitone_fiber_position {N M r : ℕ}
    (f : Fin N → Fin M) (hf : Antitone f) (a : Fin M)
    (hc : (Finset.univ.filter (fun i ↦ f i = a)).card = r) (t : Fin r) :
    ((Finset.univ.filter (fun i ↦ f i = a)).orderEmbOfFin hc t).val =
      (Finset.univ.filter (fun i ↦ a < f i)).card + t.val := by
  let s := Finset.univ.filter (fun i ↦ f i = a)
  let more := Finset.univ.filter (fun i ↦ a < f i)
  let e := s.orderEmbOfFin hc
  have he (u : Fin r) : f (e u) = a := by
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem s hc u)).2
  have hset : Finset.Iio (e t) = more ∪ (Finset.Iio t).image e := by
    ext i
    simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hit
      have hfi : a ≤ f i := (he t).symm ▸ hf hit.le
      rcases hfi.eq_or_lt with h | h
      · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩
        let u := (s.orderIsoOfFin hc).symm ⟨i, his⟩
        have hui : e u = i := congrArg Subtype.val ((s.orderIsoOfFin hc).apply_symm_apply ⟨i, his⟩)
        exact Or.inr ⟨u, (e.lt_iff_lt).mp (hui ▸ hit), hui⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rintro (hi | ⟨u, hut, rfl⟩)
      · have ha : a < f i := (Finset.mem_filter.mp hi).2
        by_contra hn
        have hle : f i ≤ a := (he t) ▸ hf (le_of_not_gt hn)
        exact (not_lt_of_ge hle) ha
      · exact e.strictMono hut
  have hd : Disjoint more ((Finset.Iio t).image e) := by
    apply Finset.disjoint_left.mpr
    intro i hi him
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp him
    have h := (Finset.mem_filter.mp hi).2
    rw [he u] at h
    exact (lt_irrefl a) h
  have hcard := congrArg Finset.card hset
  rw [Fin.card_Iio, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ e.injective, Fin.card_Iio] at hcard
  exact hcard

private theorem block_row_partition {N M : ℕ} (f : Fin N → Fin M) (a : Fin M) :
    ((Finset.univ.filter (fun i ↦ f i < a)).card : ℝ) +
      (Finset.univ.filter (fun i ↦ f i = a)).card +
      (Finset.univ.filter (fun i ↦ a < f i)).card = N := by
  have hsum : (∑ i : Fin N,
      ((if f i < a then 1 else 0) + (if f i = a then 1 else 0) +
        (if a < f i then 1 else 0) : ℝ)) = N := by
    calc
      _ = ∑ _ : Fin N, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases lt_trichotomy (f i) a with h | h | h
        · simp [h, h.ne, h.not_gt]
        · simp [h]
        · simp [h, h.ne.symm, h.not_gt]
      _ = _ := by simp
  simpa only [Finset.sum_add_distrib, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using hsum

/-- The two noncompact shifts and the two row lengths have the same
adjusted origin on a balanced block. -/
private theorem balanced_block_shift_origin (hd : d.IsValid)
    (hbal : (d.block k).topSize = (d.block k).bottomSize) :
    d.noncompactShift true k + (p : ℝ) -
        2 * (Finset.univ.filter (fun i ↦ k < d.topBlock i)).card =
      d.noncompactShift false k + (q : ℝ) -
        2 * (Finset.univ.filter (fun j ↦ k < d.bottomBlock j)).card := by
  have ht (P : Fin d.length → Prop) [DecidablePred P] :
      (∑ a : Fin d.length, if P a then ((d.block a).topSize : ℝ) else 0) =
        ((Finset.univ.filter (fun i ↦ P (d.topBlock i))).card : ℝ) := by
    simp_rw [← hd.2.2.1]
    exact fiber_card_sum d.topBlock P
  have hb (P : Fin d.length → Prop) [DecidablePred P] :
      (∑ a : Fin d.length, if P a then ((d.block a).bottomSize : ℝ) else 0) =
        ((Finset.univ.filter (fun i ↦ P (d.bottomBlock i))).card : ℝ) := by
    simp_rw [← hd.2.2.2.1]
    exact fiber_card_sum d.bottomBlock P
  have hp := block_row_partition d.topBlock k
  have hq := block_row_partition d.bottomBlock k
  rw [hd.2.2.1 k] at hp
  rw [hd.2.2.2.1 k, ← hbal] at hq
  simp only [UnitaryBlockDatum.noncompactShift, Bool.false_eq_true, if_true, if_false]
  rw [hb (fun a ↦ a < k), hb (fun a ↦ k < a),
    ht (fun a ↦ a < k), ht (fun a ↦ k < a)]
  linarith

/-- The shifted coordinate in the top compact row. -/
def unitaryTopSite (μ : UnitaryWeight p q) (i : Fin p) : ℝ :=
  μ.top i + (p : ℝ) - 1 - 2 * i.val

/-- The shifted coordinate in the bottom compact row. -/
def unitaryBottomSite (μ : UnitaryWeight p q) (j : Fin q) : ℝ :=
  μ.bottom j + (q : ℝ) - 1 - 2 * j.val

/-- The multiset of all coordinates of the compact weight plus twice
the compact half-sum, retaining both row multiplicities. -/
def unitaryShiftedSites (μ : UnitaryWeight p q) : Multiset ℝ :=
  Finset.univ.val.map (unitaryTopSite μ) +
    Finset.univ.val.map (unitaryBottomSite μ)

private def topBlockIndex (hd : d.IsValid) :
    Fin (d.block k).topSize ↪o Fin p :=
  (Finset.univ.filter (fun i ↦ d.topBlock i = k)).orderEmbOfFin (hd.2.2.1 k)

private def bottomBlockIndex (hd : d.IsValid)
    (hbal : (d.block k).topSize = (d.block k).bottomSize) :
    Fin (d.block k).topSize ↪o Fin q :=
  (Finset.univ.filter (fun j ↦ d.bottomBlock j = k)).orderEmbOfFin
    ((hd.2.2.2.1 k).trans hbal.symm)

private theorem paired_block_sites (hd : d.IsValid)
    (hbal : (d.block k).topSize = (d.block k).bottomSize)
    (t : Fin (d.block k).topSize) :
    unitaryTopSite (d.reversed k).lowestWeight (topBlockIndex d k hd t) =
      unitaryBottomSite d.lowestWeight (bottomBlockIndex d k hd hbal t) ∧
    unitaryBottomSite (d.reversed k).lowestWeight (bottomBlockIndex d k hd hbal t) =
      unitaryTopSite d.lowestWeight (topBlockIndex d k hd t) := by
  let i := topBlockIndex d k hd t
  let j := bottomBlockIndex d k hd hbal t
  have hi : d.topBlock i = k :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hd.2.2.1 k) t)).2
  have hj : d.bottomBlock j = k :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _
      ((hd.2.2.2.1 k).trans hbal.symm) t)).2
  have hip : (i.val : ℝ) =
      (Finset.univ.filter (fun i ↦ k < d.topBlock i)).card + (t.val : ℝ) := by
    exact_mod_cast antitone_fiber_position d.topBlock hd.2.2.2.2.1 k (hd.2.2.1 k) t
  have hjp : (j.val : ℝ) =
      (Finset.univ.filter (fun j ↦ k < d.bottomBlock j)).card + (t.val : ℝ) := by
    exact_mod_cast antitone_fiber_position d.bottomBlock hd.2.2.2.2.2.1 k
      ((hd.2.2.2.1 k).trans hbal.symm) t
  have hshift := balanced_block_shift_origin d k hd hbal
  change unitaryTopSite (d.reversed k).lowestWeight i =
      unitaryBottomSite d.lowestWeight j ∧
    unitaryBottomSite (d.reversed k).lowestWeight j = unitaryTopSite d.lowestWeight i
  simp only [unitaryTopSite, unitaryBottomSite]
  rw [unitaryDatum_reversed_lowest_top, unitaryDatum_reversed_lowest_bottom]
  simp only [hi, hj, if_true, UnitaryBlockDatum.lowestWeight, hip, hjp]
  constructor <;> linarith

private theorem fiber_map_orderEmb {N M r : ℕ} (s : Finset (Fin N)) (u : Finset (Fin M))
    (hs : s.card = r) (hu : u.card = r) (f : Fin N → ℝ) (g : Fin M → ℝ)
    (h : ∀ t : Fin r, f (s.orderEmbOfFin hs t) = g (u.orderEmbOfFin hu t)) :
    s.val.map f = u.val.map g := by
  have hs' : Finset.univ.val.map (s.orderEmbOfFin hs) = s.val :=
    congrArg Finset.val (Finset.map_orderEmbOfFin_univ s hs)
  have hu' : Finset.univ.val.map (u.orderEmbOfFin hu) = u.val :=
    congrArg Finset.val (Finset.map_orderEmbOfFin_univ u hu)
  rw [← hs', ← hu', Multiset.map_map, Multiset.map_map]
  exact congrArg (fun f : Fin r → ℝ ↦ Finset.univ.val.map f) (funext h)

private theorem map_filter_partition {I : Type*} (s : Multiset I) (P : I → Prop)
    [DecidablePred P] (f : I → ℝ) :
    s.map f = (s.filter P).map f + (s.filter (fun i ↦ ¬ P i)).map f := by
  rw [← Multiset.map_add, Multiset.filter_add_not]

/-- Reversal of a balanced block exchanges its two shifted compact
strings and preserves the entire shifted-site multiset. No split-exponent
condition is needed for this numerical identity. -/
theorem unitaryDatum_reversed_shiftedSites (hd : d.IsValid)
    (hbal : (d.block k).topSize = (d.block k).bottomSize) :
    unitaryShiftedSites (d.reversed k).lowestWeight = unitaryShiftedSites d.lowestWeight := by
  let st := Finset.univ.filter (fun i ↦ d.topBlock i = k)
  let sb := Finset.univ.filter (fun j ↦ d.bottomBlock j = k)
  have ht : st.val.map (unitaryTopSite (d.reversed k).lowestWeight) =
      sb.val.map (unitaryBottomSite d.lowestWeight) :=
    fiber_map_orderEmb st sb (hd.2.2.1 k) ((hd.2.2.2.1 k).trans hbal.symm) _ _
      (fun t ↦ (paired_block_sites d k hd hbal t).1)
  have hb : sb.val.map (unitaryBottomSite (d.reversed k).lowestWeight) =
      st.val.map (unitaryTopSite d.lowestWeight) :=
    fiber_map_orderEmb sb st ((hd.2.2.2.1 k).trans hbal.symm) (hd.2.2.1 k) _ _
      (fun t ↦ (paired_block_sites d k hd hbal t).2)
  have ht' : (Finset.univ.val.filter (fun i ↦ d.topBlock i ≠ k)).map
      (unitaryTopSite (d.reversed k).lowestWeight) =
      (Finset.univ.val.filter (fun i ↦ d.topBlock i ≠ k)).map (unitaryTopSite d.lowestWeight) := by
    apply Multiset.map_congr rfl
    intro i hi
    have hn := (Multiset.mem_filter.mp hi).2
    simp [unitaryTopSite, unitaryDatum_reversed_lowest_top, hn]
  have hb' : (Finset.univ.val.filter (fun j ↦ d.bottomBlock j ≠ k)).map
      (unitaryBottomSite (d.reversed k).lowestWeight) =
      (Finset.univ.val.filter (fun j ↦ d.bottomBlock j ≠ k)).map
        (unitaryBottomSite d.lowestWeight) := by
    apply Multiset.map_congr rfl
    intro j hj
    have hn := (Multiset.mem_filter.mp hj).2
    simp [unitaryBottomSite, unitaryDatum_reversed_lowest_bottom, hn]
  unfold unitaryShiftedSites
  rw [map_filter_partition Finset.univ.val (fun i ↦ d.topBlock i = k),
    map_filter_partition Finset.univ.val (fun j ↦ d.bottomBlock j = k)]
  change st.val.map (unitaryTopSite (d.reversed k).lowestWeight) + _ +
    (sb.val.map (unitaryBottomSite (d.reversed k).lowestWeight) + _) = _
  rw [ht, hb, ht', hb']
  rw [map_filter_partition Finset.univ.val (fun i ↦ d.topBlock i = k),
    map_filter_partition Finset.univ.val (fun j ↦ d.bottomBlock j = k)]
  change sb.val.map (unitaryBottomSite d.lowestWeight) + _ +
    (st.val.map (unitaryTopSite d.lowestWeight) + _) =
      st.val.map (unitaryTopSite d.lowestWeight) + _ +
        (sb.val.map (unitaryBottomSite d.lowestWeight) + _)
  ac_rfl

/-- The balanced-size hypothesis in the preceding theorem follows from
the original validity conditions for a parallelogram block. -/
theorem unitaryParallelogram_reversed_shiftedSites (hd : d.IsValid)
    (hk : (d.block k).IsParallelogram) :
    unitaryShiftedSites (d.reversed k).lowestWeight = unitaryShiftedSites d.lowestWeight := by
  apply unitaryDatum_reversed_shiftedSites d k hd
  have h := (hd.1 k).2.1
  rcases hk with hk | hk <;> simpa only [hk] using h

/-- Squaring and summing the shifted-site multiset gives precisely the
compact norm in the original unitary block conventions. -/
theorem unitaryShiftedSites_square_sum (μ : UnitaryWeight p q) :
    ((unitaryShiftedSites μ).map (fun x ↦ x ^ 2)).sum = μ.cost := by
  simp only [unitaryShiftedSites, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  rfl

theorem unitaryParallelogram_reversed_cost (hd : d.IsValid)
    (hk : (d.block k).IsParallelogram) :
    (d.reversed k).lowestWeight.cost = d.lowestWeight.cost := by
  rw [← unitaryShiftedSites_square_sum, ← unitaryShiftedSites_square_sum,
    unitaryParallelogram_reversed_shiftedSites d k hd hk]

/-- Increasing enumeration of the original top-row axes of a block. -/
def unitaryTopBlockIndex (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) : Fin (d.block k).topSize ↪o Fin p :=
  topBlockIndex d k hd

/-- Increasing enumeration of the original bottom-row axes, using the
same index set for a balanced block. -/
def unitaryBottomBlockIndex (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (hbal : (d.block k).topSize = (d.block k).bottomSize) :
    Fin (d.block k).topSize ↪o Fin q :=
  bottomBlockIndex d k hd hbal

theorem unitaryTopBlockIndex_block (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (t : Fin (d.block k).topSize) :
    d.topBlock (unitaryTopBlockIndex d k hd t) = k :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hd.2.2.1 k) t)).2

theorem unitaryBottomBlockIndex_block (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (hbal : (d.block k).topSize = (d.block k).bottomSize)
    (t : Fin (d.block k).topSize) :
    d.bottomBlock (unitaryBottomBlockIndex d k hd hbal t) = k :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _
    ((hd.2.2.2.1 k).trans hbal.symm) t)).2

/-- The actual paired axes exchange their shifted sites under reversal. -/
theorem unitaryDatum_reversed_block_sites (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (hbal : (d.block k).topSize = (d.block k).bottomSize)
    (t : Fin (d.block k).topSize) :
    unitaryTopSite (d.reversed k).lowestWeight (unitaryTopBlockIndex d k hd t) =
      unitaryBottomSite d.lowestWeight (unitaryBottomBlockIndex d k hd hbal t) ∧
    unitaryBottomSite (d.reversed k).lowestWeight (unitaryBottomBlockIndex d k hd hbal t) =
      unitaryTopSite d.lowestWeight (unitaryTopBlockIndex d k hd t) :=
  paired_block_sites d k hd hbal t

end ClassicalFPP.SectionFour
