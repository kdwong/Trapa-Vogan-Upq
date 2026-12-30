import ClassicalFPP.SectionFourUnitaryReversalSites
import ClassicalFPP.SectionFourSiteContentRestriction

noncomputable section
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

theorem unitaryFiberCardSum {N M : ℕ} (f : Fin N → Fin M) (P : Fin M → Prop)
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
theorem unitaryAntitoneFiberPosition {N M r : ℕ}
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

theorem unitaryBlockRowPartition {N M : ℕ} (f : Fin N → Fin M) (a : Fin M) :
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


def unitaryBlockTopProgression (b : UnitaryBlock) (B : ℝ) (t : Fin b.topSize) : ℝ :=
  B + b.topSize - 1 + b.orientationOffset - 2 * t.val

def unitaryBlockBottomProgression (b : UnitaryBlock) (B : ℝ) (t : Fin b.bottomSize) : ℝ :=
  B + b.bottomSize - 1 - b.orientationOffset - 2 * t.val

def unitaryBlockSites (b : UnitaryBlock) (B : ℝ) : Multiset ℝ :=
  Finset.univ.val.map (unitaryBlockTopProgression b B) +
    Finset.univ.val.map (unitaryBlockBottomProgression b B)

def unitaryDatumLowerSize {p q : ℕ} (d : UnitaryBlockDatum p q) (k : Fin d.length) : ℝ :=
  ∑ j : Fin d.length, if j < k then ((d.block j).topSize : ℝ) + (d.block j).bottomSize else 0

theorem unitaryBlockSites_card (b : UnitaryBlock) (B : ℝ) :
    (unitaryBlockSites b B).card = b.topSize + b.bottomSize := by
  simp [unitaryBlockSites]

theorem unitaryBlockSites_bounds (b : UnitaryBlock) (hb : b.IsValid)
    (B x : ℝ) (hx : x ∈ unitaryBlockSites b B) :
    B - ((b.topSize : ℝ) + b.bottomSize - 1) / 2 ≤ x ∧
      x ≤ B + ((b.topSize : ℝ) + b.bottomSize - 1) / 2 := by
  rcases hb with ⟨_, hshape, _, _⟩
  simp only [unitaryBlockSites, Multiset.mem_add, Multiset.mem_map] at hx
  rcases hx with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
  all_goals
    have ht := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt t.isLt)
    push_cast at ht
    have ht0 : (0 : ℝ) ≤ t.val := Nat.cast_nonneg _
    cases hs : b.shape <;>
      simp only [hs] at hshape <;>
      simp only [unitaryBlockTopProgression, unitaryBlockBottomProgression,
        UnitaryBlock.orientationOffset, hs]
    all_goals first
      | have hh : (b.topSize : ℝ) = b.bottomSize := by exact_mod_cast hshape
        constructor <;> linarith
      | rcases hshape with h | h
        all_goals
          have hh : (b.topSize : ℝ) + 1 = b.bottomSize ∨
              (b.bottomSize : ℝ) + 1 = b.topSize := by
            first | exact Or.inl (by exact_mod_cast h) | exact Or.inr (by exact_mod_cast h)
          rcases hh with hh | hh <;> constructor <;> linarith

private theorem map_univ_fibres {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (f : I → J) (g : I → ℝ) :
    Finset.univ.val.map g = ∑ j : J, (Finset.univ.filter (fun i ↦ f i = j)).val.map g := by
  have hm (s : Finset I) : s.val.map g = ∑ i ∈ s, ({g i} : Multiset ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih]
  simp_rw [hm, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem map_fibre_orderEmb {N r : ℕ} (s : Finset (Fin N)) (hs : s.card = r)
    (f : Fin N → ℝ) (g : Fin r → ℝ)
    (h : ∀ t, f (s.orderEmbOfFin hs t) = g t) :
    s.val.map f = Finset.univ.val.map g := by
  have he : Finset.univ.val.map (s.orderEmbOfFin hs) = s.val :=
    congrArg Finset.val (Finset.map_orderEmbOfFin_univ s hs)
  rw [← he, Multiset.map_map]
  exact congrArg (fun f : Fin r → ℝ ↦ Finset.univ.val.map f) (funext h)

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid) (k : Fin d.length)
include hd

private theorem row_origins :
    d.noncompactShift true k + (p : ℝ) -
        2 * (Finset.univ.filter (fun i ↦ k < d.topBlock i)).card =
      2 * d.rhoRadical k + (d.block k).topSize ∧
    d.noncompactShift false k + (q : ℝ) -
        2 * (Finset.univ.filter (fun j ↦ k < d.bottomBlock j)).card =
      2 * d.rhoRadical k + (d.block k).bottomSize := by
  have ht (P : Fin d.length → Prop) [DecidablePred P] :
      (∑ a, if P a then ((d.block a).topSize : ℝ) else 0) =
        ((Finset.univ.filter (fun i ↦ P (d.topBlock i))).card : ℝ) := by
    simp_rw [← hd.2.2.1]
    exact unitaryFiberCardSum d.topBlock P
  have hb (P : Fin d.length → Prop) [DecidablePred P] :
      (∑ a, if P a then ((d.block a).bottomSize : ℝ) else 0) =
        ((Finset.univ.filter (fun i ↦ P (d.bottomBlock i))).card : ℝ) := by
    simp_rw [← hd.2.2.2.1]
    exact unitaryFiberCardSum d.bottomBlock P
  have hboth (P : Fin d.length → Prop) [DecidablePred P] :
      (∑ a, if P a then ((d.block a).topSize : ℝ) + (d.block a).bottomSize else 0) =
        ((Finset.univ.filter (fun i ↦ P (d.topBlock i))).card : ℝ) +
          (Finset.univ.filter (fun i ↦ P (d.bottomBlock i))).card := by
    rw [← ht P, ← hb P, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  have hp := unitaryBlockRowPartition d.topBlock k
  have hq := unitaryBlockRowPartition d.bottomBlock k
  rw [hd.2.2.1 k] at hp
  rw [hd.2.2.2.1 k] at hq
  simp only [UnitaryBlockDatum.rhoRadical, UnitaryBlockDatum.noncompactShift,
    Bool.false_eq_true, if_false, if_true]
  rw [hboth (fun a ↦ a < k), hboth (fun a ↦ k < a),
    hb (fun a ↦ a < k), hb (fun a ↦ k < a),
    ht (fun a ↦ a < k), ht (fun a ↦ k < a)]
  constructor <;> linarith

theorem unitaryDatum_top_progression (t : Fin (d.block k).topSize) :
    unitaryTopSite d.lowestWeight
        ((Finset.univ.filter (fun i ↦ d.topBlock i = k)).orderEmbOfFin (hd.2.2.1 k) t) =
      unitaryBlockTopProgression (d.block k) ((d.block k).content + d.rhoRadical k) t := by
  let i := ((Finset.univ.filter (fun i ↦ d.topBlock i = k)).orderEmbOfFin (hd.2.2.1 k) t)
  have hi : d.topBlock i = k := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hd.2.2.1 k) t)).2
  have hip : (i.val : ℝ) =
      (Finset.univ.filter (fun i ↦ k < d.topBlock i)).card + (t.val : ℝ) := by
    exact_mod_cast unitaryAntitoneFiberPosition d.topBlock hd.2.2.2.2.1 k (hd.2.2.1 k) t
  have h := (row_origins d hd k).1
  change d.lowestWeight.top i + (p : ℝ) - 1 - 2 * i.val = _
  simp only [UnitaryBlockDatum.lowestWeight, hi, unitaryBlockTopProgression, hip]
  linarith

theorem unitaryDatum_bottom_progression (t : Fin (d.block k).bottomSize) :
    unitaryBottomSite d.lowestWeight
        ((Finset.univ.filter (fun i ↦ d.bottomBlock i = k)).orderEmbOfFin (hd.2.2.2.1 k) t) =
      unitaryBlockBottomProgression (d.block k) ((d.block k).content + d.rhoRadical k) t := by
  let i := ((Finset.univ.filter (fun i ↦ d.bottomBlock i = k)).orderEmbOfFin (hd.2.2.2.1 k) t)
  have hi : d.bottomBlock i = k := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hd.2.2.2.1 k) t)).2
  have hip : (i.val : ℝ) =
      (Finset.univ.filter (fun i ↦ k < d.bottomBlock i)).card + (t.val : ℝ) := by
    exact_mod_cast unitaryAntitoneFiberPosition d.bottomBlock hd.2.2.2.2.2.1 k (hd.2.2.2.1 k) t
  have h := (row_origins d hd k).2
  change d.lowestWeight.bottom i + (q : ℝ) - 1 - 2 * i.val = _
  simp only [UnitaryBlockDatum.lowestWeight, hi, unitaryBlockBottomProgression, hip]
  linarith

theorem unitaryDatum_shiftedSites_blocks :
    unitaryShiftedSites d.lowestWeight =
      ∑ k : Fin d.length, unitaryBlockSites (d.block k) ((d.block k).content + d.rhoRadical k) := by
  rw [unitaryShiftedSites, map_univ_fibres d.topBlock, map_univ_fibres d.bottomBlock]
  simp only [unitaryBlockSites, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    exact map_fibre_orderEmb _ (hd.2.2.1 k) _ _ (unitaryDatum_top_progression d hd k)
  · apply Finset.sum_congr rfl
    intro k _
    exact map_fibre_orderEmb _ (hd.2.2.2.1 k) _ _ (unitaryDatum_bottom_progression d hd k)

theorem unitaryDatum_totalSize :
    (∑ j : Fin d.length, (((d.block j).topSize : ℝ) + (d.block j).bottomSize)) = p + q := by
  have ht := unitaryFiberCardSum d.topBlock (fun _ ↦ True)
  have hb := unitaryFiberCardSum d.bottomBlock (fun _ ↦ True)
  simp only [if_true, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at ht hb
  simp_rw [hd.2.2.1] at ht
  simp_rw [hd.2.2.2.1] at hb
  rw [Finset.sum_add_distrib, ht, hb]

theorem unitaryDatum_rhoRadical_lowerSize :
    d.rhoRadical k = unitaryDatumLowerSize d k +
      (((d.block k).topSize : ℝ) + (d.block k).bottomSize - (p + q)) / 2 := by
  let m := fun j : Fin d.length ↦ ((d.block j).topSize : ℝ) + (d.block j).bottomSize
  have hp : (∑ j, if j < k then m j else 0) + m k +
      (∑ j, if k < j then m j else 0) = p + q := by
    have he (j : Fin d.length) :
        (if j < k then m j else 0) + (if j = k then m j else 0) +
          (if k < j then m j else 0) = m j := by
      rcases lt_trichotomy j k with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne.symm, h.not_gt]
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ he j)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
    exact hh.trans (unitaryDatum_totalSize d hd)
  change ((∑ j, if j < k then m j else 0) / 2 -
      (∑ j, if k < j then m j else 0) / 2) =
    (∑ j, if j < k then m j else 0) + (m k - (p + q)) / 2
  linarith

omit hd in
theorem unitaryDatumLowerSize_step (l k : Fin d.length) (hlk : l < k) :
    unitaryDatumLowerSize d l + ((d.block l).topSize : ℝ) + (d.block l).bottomSize ≤
      unitaryDatumLowerSize d k := by
  let m := fun j : Fin d.length ↦ ((d.block j).topSize : ℝ) + (d.block j).bottomSize
  have hp (j : Fin d.length) :
      (if j < l then m j else 0) + (if j = l then m j else 0) ≤
        (if j < k then m j else 0) := by
    have hm : 0 ≤ m j := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    split_ifs <;> first | omega | linarith
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hp j)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    unitaryDatumLowerSize, m, add_assoc] using h

theorem unitaryDatum_blockSites_strict_order (l k : Fin d.length) (hlk : l < k)
    (x y : ℝ)
    (hx : x ∈ unitaryBlockSites (d.block l) ((d.block l).content + d.rhoRadical l))
    (hy : y ∈ unitaryBlockSites (d.block k) ((d.block k).content + d.rhoRadical k)) : x < y := by
  have hx' := (unitaryBlockSites_bounds (d.block l) (hd.1 l) _ x hx).2
  have hy' := (unitaryBlockSites_bounds (d.block k) (hd.1 k) _ y hy).1
  rw [unitaryDatum_rhoRadical_lowerSize d hd l] at hx'
  rw [unitaryDatum_rhoRadical_lowerSize d hd k] at hy'
  have hc := hd.2.1 hlk
  have hs := unitaryDatumLowerSize_step d l k hlk
  linarith

theorem unitaryDatum_topSite_mem_block (i : Fin p) :
    unitaryTopSite d.lowestWeight i ∈
      unitaryBlockSites (d.block (d.topBlock i))
        ((d.block (d.topBlock i)).content + d.rhoRadical (d.topBlock i)) := by
  let k := d.topBlock i
  let s := Finset.univ.filter (fun j ↦ d.topBlock j = k)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let t := (s.orderIsoOfFin (hd.2.2.1 k)).symm ⟨i, hi⟩
  have he : s.orderEmbOfFin (hd.2.2.1 k) t = i :=
    congrArg Subtype.val ((s.orderIsoOfFin (hd.2.2.1 k)).apply_symm_apply ⟨i, hi⟩)
  have hv := unitaryDatum_top_progression d hd k t
  change unitaryTopSite d.lowestWeight (s.orderEmbOfFin (hd.2.2.1 k) t) = _ at hv
  rw [he] at hv
  change unitaryTopSite d.lowestWeight i ∈ unitaryBlockSites (d.block k) _
  rw [hv]
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨t, by simp, rfl⟩))

theorem unitaryDatum_bottomSite_mem_block (i : Fin q) :
    unitaryBottomSite d.lowestWeight i ∈
      unitaryBlockSites (d.block (d.bottomBlock i))
        ((d.block (d.bottomBlock i)).content + d.rhoRadical (d.bottomBlock i)) := by
  let k := d.bottomBlock i
  let s := Finset.univ.filter (fun j ↦ d.bottomBlock j = k)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let t := (s.orderIsoOfFin (hd.2.2.2.1 k)).symm ⟨i, hi⟩
  have he : s.orderEmbOfFin (hd.2.2.2.1 k) t = i :=
    congrArg Subtype.val ((s.orderIsoOfFin (hd.2.2.2.1 k)).apply_symm_apply ⟨i, hi⟩)
  have hv := unitaryDatum_bottom_progression d hd k t
  change unitaryBottomSite d.lowestWeight (s.orderEmbOfFin (hd.2.2.2.1 k) t) = _ at hv
  rw [he] at hv
  change unitaryBottomSite d.lowestWeight i ∈ unitaryBlockSites (d.block k) _
  rw [hv]
  exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨t, by simp, rfl⟩))

end ClassicalFPP.SectionFour
