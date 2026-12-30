import ClassicalFPP.SectionFourFoldedNilradicalWeights
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! The local shifted-site coordinates of an actual positive content factor.
All cardinalities refer to the full original set of axes. -/

noncomputable section
open scoped Classical BigOperators

set_option maxHeartbeats 700000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

/-- The original axes having one specified signed content. -/
def contentLevelIndexSet (c : Fin n → ℝ) (a : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ c i = a)

/-- The number of original axes strictly above one content level. -/
def contentAboveCount (c : Fin n → ℝ) (a : ℝ) : ℕ :=
  (Finset.univ.filter (fun i ↦ a < c i)).card

/-- The number of original axes strictly below one content level. -/
def contentBelowCount (c : Fin n → ℝ) (a : ℝ) : ℕ :=
  (Finset.univ.filter (fun i ↦ c i < a)).card

/-- The common local translation of the shifted compact coordinates. -/
def contentLocalSiteOffset (c : Fin n → ℝ) (a : ℝ) : ℤ :=
  (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card +
    2 * ((contentAboveCount c a : ℤ) + contentBelowCount c (-a)) - n

private theorem gradingSign_positive_level (a x : ℝ) :
    gradingSign (a + x) = 1 - (if x = -a then 1 else 0) -
      2 * (if x < -a then 1 else 0) := by
  rcases lt_trichotomy x (-a) with h | h | h
  · rw [gradingSign_of_neg (by linarith)]
    simp [h, h.ne]
  · rw [h]
    norm_num [gradingSign]
  · rw [gradingSign_of_pos (by linarith)]
    simp [h.not_gt, h.ne.symm]

private theorem gradingSign_negative_level (a x : ℝ) :
    gradingSign (-a + x) = -1 + (if x = a then 1 else 0) +
      2 * (if a < x then 1 else 0) := by
  rcases lt_trichotomy x a with h | h | h
  · rw [gradingSign_of_neg (by linarith)]
    simp [h.not_gt, h.ne]
  · rw [h]
    norm_num [gradingSign]
  · rw [gradingSign_of_pos (by linarith)]
    simp [h, h.ne.symm]

private theorem int_card_filter (P : Fin n → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℤ) = ∑ i : Fin n, if P i then 1 else 0 := by
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

/-- The radical determinant coefficient on an actual positive axis.
The full original axis set, including zero contents, contributes. -/
theorem symplecticRadicalWeightCoefficient_positive_level
    (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (i : Fin n) (hi : c i = a) :
    symplecticRadicalWeightCoefficient c i =
      1 + (n : ℤ) - (contentLevelIndexSet c (-a)).card -
        2 * contentBelowCount c (-a) := by
  rw [symplecticRadicalWeightCoefficient, hi, gradingSign_of_pos ha]
  simp_rw [gradingSign_positive_level]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← int_card_filter, ← int_card_filter]
  simp only [contentLevelIndexSet, contentBelowCount]
  ring

/-- The radical determinant coefficient on an actual negative axis. -/
theorem symplecticRadicalWeightCoefficient_negative_level
    (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (i : Fin n) (hi : c i = -a) :
    symplecticRadicalWeightCoefficient c i =
      -1 + (contentLevelIndexSet c a).card + 2 * contentAboveCount c a - (n : ℤ) := by
  rw [symplecticRadicalWeightCoefficient, hi, gradingSign_of_neg (neg_neg_of_pos ha)]
  simp_rw [gradingSign_negative_level]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg,
    mul_one]
  rw [← int_card_filter, ← int_card_filter]
  simp only [contentLevelIndexSet, contentAboveCount]
  ring

/-- Increasing enumeration of the original axes at a signed level. -/
def contentLevelIndex (c : Fin n → ℝ) (a : ℝ) :
    Fin (contentLevelIndexSet c a).card ↪o Fin n :=
  (contentLevelIndexSet c a).orderEmbOfFin rfl

theorem contentLevelIndex_level (c : Fin n → ℝ) (a : ℝ)
    (t : Fin (contentLevelIndexSet c a).card) :
    c (contentLevelIndex c a t) = a :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ rfl t)).2

/-- In a decreasing real sequence, the increasing enumeration of a
level begins immediately after all strictly larger values. -/
theorem antitone_real_level_position (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ)
    (t : Fin (contentLevelIndexSet c a).card) :
    (contentLevelIndex c a t).val = contentAboveCount c a + t.val := by
  let s := contentLevelIndexSet c a
  let more := Finset.univ.filter (fun i ↦ a < c i)
  let e := s.orderEmbOfFin rfl
  have he (u : Fin s.card) : c (e u) = a := contentLevelIndex_level c a u
  have hset : Finset.Iio (e t) = more ∪ (Finset.Iio t).image e := by
    ext i
    simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hit
      have hci : a ≤ c i := (he t).symm ▸ hc hit.le
      rcases hci.eq_or_lt with h | h
      · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩
        let u := (s.orderIsoOfFin rfl).symm ⟨i, his⟩
        have hui : e u = i :=
          congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i, his⟩)
        exact Or.inr ⟨u, (e.lt_iff_lt).mp (hui ▸ hit), hui⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rintro (hi | ⟨u, hut, rfl⟩)
      · have ha : a < c i := (Finset.mem_filter.mp hi).2
        by_contra hn
        have hle : c i ≤ a := (he t) ▸ hc (le_of_not_gt hn)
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

private theorem content_level_card_partition (c : Fin n → ℝ) (a : ℝ) :
    contentBelowCount c a + (contentLevelIndexSet c a).card + contentAboveCount c a = n := by
  have hsum : (∑ i : Fin n,
      ((if c i < a then 1 else 0) + (if c i = a then 1 else 0) +
        (if a < c i then 1 else 0) : ℕ)) = n := by
    calc
      _ = ∑ _ : Fin n, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases lt_trichotomy (c i) a with h | h | h
        · simp [h, h.ne, h.not_gt]
        · simp [h]
        · simp [h, h.ne.symm, h.not_gt]
      _ = _ := by simp
  simpa only [Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.sum_filter,
    contentBelowCount, contentLevelIndexSet, contentAboveCount] using hsum

/-- Decreasing enumeration of the original negative axes of a positive level. -/
def contentNegativeLevelIndex (c : Fin n → ℝ) (a : ℝ) :
    Fin (contentLevelIndexSet c (-a)).card → Fin n :=
  fun t ↦ contentLevelIndex c (-a) t.rev

theorem contentNegativeLevelIndex_level (c : Fin n → ℝ) (a : ℝ)
    (t : Fin (contentLevelIndexSet c (-a)).card) :
    c (contentNegativeLevelIndex c a t) = -a :=
  contentLevelIndex_level c (-a) t.rev

/-- The decreasing negative enumeration begins after the smaller
negative levels, counted from the final original axis. -/
theorem antitone_negative_level_position (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ)
    (t : Fin (contentLevelIndexSet c (-a)).card) :
    (contentNegativeLevelIndex c a t).val = n - 1 - (contentBelowCount c (-a) + t.val) := by
  have hi := antitone_real_level_position c hc (-a) t.rev
  have hcard := content_level_card_partition c (-a)
  have ht := t.isLt
  simp only [contentNegativeLevelIndex, Fin.val_rev] at hi ⊢
  omega

/-- The positive native factor coordinate, shifted by its local compact
half-sum, is the original signed site plus the computed common offset. -/
theorem contentLocal_top_shifted_site
    (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ) (ha : 0 < a)
    (μ : Fin n → ℤ) (t : Fin (contentLevelIndexSet c a).card) :
    let i := contentLevelIndex c a t
    μ i + (n : ℤ) + 1 - symplecticRadicalWeightCoefficient c i +
      ((contentLevelIndexSet c a).card - 1 - 2 * (t.val : ℤ)) =
        site μ i + contentLocalSiteOffset c a := by
  intro i
  have hs := symplecticRadicalWeightCoefficient_positive_level c a ha i
    (contentLevelIndex_level c a t)
  have hi := antitone_real_level_position c hc a t
  have hiZ : (i.val : ℤ) = (contentAboveCount c a : ℤ) + t.val := by exact_mod_cast hi
  rw [hs]
  simp only [site, contentLocalSiteOffset]
  omega

/-- The negative native factor coordinate uses the reversed axis order
and gives the negative original site with the identical local offset. -/
theorem contentLocal_bottom_shifted_site
    (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ) (ha : 0 < a)
    (μ : Fin n → ℤ) (t : Fin (contentLevelIndexSet c (-a)).card) :
    let j := contentNegativeLevelIndex c a t;
    -μ j + (n : ℤ) + 1 + symplecticRadicalWeightCoefficient c j +
      ((contentLevelIndexSet c (-a)).card - 1 - 2 * (t.val : ℤ)) =
        -site μ j + contentLocalSiteOffset c a := by
  intro j
  have hs := symplecticRadicalWeightCoefficient_negative_level c a ha j
    (contentNegativeLevelIndex_level c a t)
  have hi : j.val = contentAboveCount c (-a) + t.rev.val :=
    antitone_real_level_position c hc (-a) t.rev
  have hcard := content_level_card_partition c (-a)
  have ht := t.isLt
  have hjNat : j.val + contentBelowCount c (-a) + t.val + 1 = n := by
    simp only [Fin.val_rev] at hi
    omega
  have hjZ : (j.val : ℤ) + contentBelowCount c (-a) + t.val + 1 = (n : ℤ) := by
    exact_mod_cast hjNat
  rw [hs]
  simp only [site, contentLocalSiteOffset]
  omega

/-- Equality on one finite set of axes extends to all axes when every
coordinate on the complement is fixed. All multiplicities are retained. -/
theorem full_axis_multiset_eq_of_level_and_complement
    {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (f g : I → ℝ)
    (hlevel : S.val.map f = S.val.map g)
    (houtside : ∀ i, i ∉ S → f i = g i) :
    Finset.univ.val.map f = Finset.univ.val.map g := by
  have hfilterFin : Finset.univ.filter (fun i ↦ i ∈ S) = S := by
    ext i
    simp
  have hfilter : Finset.univ.val.filter (fun i ↦ i ∈ S) = S.val := by
    rw [← Finset.filter_val, hfilterFin]
  have hpartition (h : I → ℝ) :
      Finset.univ.val.map h = S.val.map h +
        (Finset.univ.val.filter (fun i ↦ i ∉ S)).map h := by
    rw [← hfilter, ← Multiset.map_add, Multiset.filter_add_not]
  have hrest : (Finset.univ.val.filter (fun i ↦ i ∉ S)).map f =
      (Finset.univ.val.filter (fun i ↦ i ∉ S)).map g := by
    apply Multiset.map_congr rfl
    intro i hi
    exact houtside i (Multiset.mem_filter.mp hi).2
  rw [hpartition f, hpartition g, hlevel, hrest]

/-- A common translation can be cancelled from an equality of real
multisets, with no restriction on repeated entries. -/
theorem translated_multiset_eq_iff (s t : Multiset ℝ) (δ : ℝ) :
    s.map (fun x ↦ x + δ) = t.map (fun x ↦ x + δ) ↔ s = t := by
  constructor
  · intro h
    exact Multiset.map_injective (f := fun x : ℝ ↦ x + δ)
      (fun x y h ↦ add_right_cancel h) h
  · exact congrArg (Multiset.map (fun x ↦ x + δ))

/-- The local shifted-site comparison suffices after cancelling its
common offset and retaining the fixed complementary axes. -/
theorem full_axis_multiset_eq_of_translated_level
    {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (f g : I → ℝ) (δ : ℝ)
    (hlevel : S.val.map (fun i ↦ f i + δ) = S.val.map (fun i ↦ g i + δ))
    (houtside : ∀ i, i ∉ S → f i = g i) :
    Finset.univ.val.map f = Finset.univ.val.map g := by
  apply full_axis_multiset_eq_of_level_and_complement S f g _ houtside
  apply (translated_multiset_eq_iff (S.val.map f) (S.val.map g) δ).mp
  simpa only [Multiset.map_map, Function.comp_def] using hlevel

end ClassicalFPP.SectionFour
