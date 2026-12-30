import ClassicalFPP.UnitaryBlockRows

/-! Boundary inequalities for the two rows of the prescribed lowest weight. -/
noncomputable section
open scoped Classical
open ClassicalFPP.UnitaryRows

namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The Boolean records which row is raised. -/
def direction (r : Bool) : UnitaryDirection := if r then .plus else .minus

theorem exists_direction (ε : UnitaryDirection) : ∃ r, ε = direction r := by
  cases ε
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

def Paired (B : UnitaryBlock) := 0 < B.topSize ∧ 0 < B.bottomSize

def Fits (B : UnitaryBlock) (r : Bool) :=
  B.shape = .rectangle ∨ B.shape = (if r then .parallelogramMinus else .parallelogramPlus)

theorem paired_of_fits {B : UnitaryBlock} (hB : B.IsValid) {r : Bool} (h : Fits B r) :
    Paired B := by
  obtain ⟨pos, size, _⟩ := hB
  unfold Paired
  cases r <;> rcases h with h | h <;> rw [h] at size <;> change B.topSize = B.bottomSize at size <;> omega

theorem paired_of_reaches {d : UnitaryBlockDatum p q} {k : Fin d.length} {h : ℝ}
    (hit : d.Reaches k h) : Paired (d.block k) := by
  obtain ⟨i, _⟩ := hit
  exact lt_min_iff.mp (Nat.zero_lt_of_lt i.isLt)

variable {a b k : Fin d.length} {r : Bool}

def Below (r : Bool) (k : Fin d.length) := ∀ j, j < k → d.entry r j < d.entry r k
def Above (r : Bool) (k : Fin d.length) := ∀ j, k < j → d.entry r k < d.entry r j
def Flat (a b : Fin d.length) (r : Bool) :=
  ∀ j, a ≤ j → j ≤ b → d.entry r j = d.entry r a
def Free (a b : Fin d.length) (r : Bool) :=
  0 < blockRowSize r (d.block b) ∧ 0 < blockRowSize (!r) (d.block a) ∧
  d.Above r b ∧ d.Below (!r) a

private theorem below_tie (hd : d.IsValid) (hn : ¬d.Below r k) :
    ∃ j : Fin d.length, j.val + 1 = k.val ∧ d.entry r j = d.entry r k := by
  unfold Below at hn
  push Not at hn
  obtain ⟨i, hi, he⟩ := hn
  let j : Fin d.length := ⟨k.val - 1, by omega⟩
  have adj : j.val + 1 = k.val := by dsimp [j]; omega
  exact ⟨j, adj, le_antisymm (d.entry_mono hd r (by omega))
    (he.trans (d.entry_mono hd r (by omega)))⟩

private theorem above_tie (hd : d.IsValid) (hn : ¬d.Above r k) :
    ∃ j : Fin d.length, k.val + 1 = j.val ∧ d.entry r k = d.entry r j := by
  unfold Above at hn
  push Not at hn
  obtain ⟨i, hi, he⟩ := hn
  let j : Fin d.length := ⟨k.val + 1, by omega⟩
  have adj : k.val + 1 = j.val := rfl
  exact ⟨j, adj, le_antisymm (d.entry_mono hd r (by omega))
    ((d.entry_mono hd r (by omega : j ≤ i)).trans he)⟩

private theorem one_below (hd : d.IsValid) (k : Fin d.length) :
    d.Below true k ∨ d.Below false k := by
  by_contra! h
  obtain ⟨a, ha, ht⟩ := d.below_tie hd h.1
  obtain ⟨b, hb, hb'⟩ := d.below_tie hd h.2
  obtain rfl : a = b := by omega
  have inc := hd.2.1 (show a < k by omega)
  change (d.block _).content < (d.block _).content at inc
  linarith! [d.entry_sum true a, d.entry_sum true k]

private theorem one_above (hd : d.IsValid) (k : Fin d.length) :
    d.Above true k ∨ d.Above false k := by
  by_contra! h
  obtain ⟨a, ha, ht⟩ := d.above_tie hd h.1
  obtain ⟨b, hb, hb'⟩ := d.above_tie hd h.2
  obtain rfl : a = b := by omega
  have inc := hd.2.1 (show k < a by omega)
  change (d.block _).content < (d.block _).content at inc
  linarith! [d.entry_sum true a, d.entry_sum true k]

/-- An excess of one coordinate in the opposite row precludes equality
on either side. The analogous one-sided assertion holds at a parallelogram. -/
private theorem strict_lower (hd : d.IsValid)
    (lo : blockRowImbalance r (d.block k) + blockRowOrientation r (d.block k) = 1/2) :
    d.Below r k := by
  by_contra hn
  obtain ⟨j, hj, eq⟩ := d.below_tie hd hn
  have inc := hd.2.1 (show j < k by omega)
  change (d.block _).content < (d.block _).content at inc
  linarith [d.entry_step r hj, (blockRowImbalance_endpoints _ (hd.1 j) r).2]

private theorem strict_upper (hd : d.IsValid)
    (hi : blockRowImbalance r (d.block k) - blockRowOrientation r (d.block k) = 1/2) :
    d.Above r k := by
  by_contra hn
  obtain ⟨j, hj, eq⟩ := d.above_tie hd hn
  have inc := hd.2.1 (show k < j by omega)
  change (d.block _).content < (d.block _).content at inc
  linarith [d.entry_step r hj, (blockRowImbalance_endpoints _ (hd.1 j) r).1]

private theorem heavy (hd : d.IsValid)
    (h : blockRowSize r (d.block k) < blockRowSize (!r) (d.block k)) :
    d.Below r k ∧ d.Above r k := by
  have hs := (hd.1 k).2.1
  have eq : blockRowSize r (d.block k) + 1 = blockRowSize (!r) (d.block k) ∧
      (d.block k).shape = .trapezoid := by
    cases he : (d.block k).shape <;> cases r <;>
      simp [he, blockRowSize] at hs h ⊢ <;> omega
  have hsize : (blockRowSize r (d.block k) : ℝ) + 1 =
      blockRowSize (!r) (d.block k) := by exact_mod_cast eq.1
  constructor
  · apply d.strict_lower hd
    simp [blockRowImbalance, blockRowOrientation, UnitaryBlock.orientationOffset, eq.2,
      ← hsize]
  · apply d.strict_upper hd
    simp [blockRowImbalance, blockRowOrientation, UnitaryBlock.orientationOffset, eq.2,
      ← hsize]

private theorem size_pos (hd : d.IsValid) (r : Bool) (k : Fin d.length)
    (absent : blockRowSize r (d.block k) = 0) :
    d.Below r k ∧ d.Above r k := by
  apply d.heavy hd
  have := (hd.1 k).1
  cases r <;> simp [blockRowSize] at absent ⊢ <;> omega

private theorem row_ends {n m : ℕ} (f : Fin n → Fin m) (hf : Antitone f)
    (x : Fin m → ℝ) (k : Fin m) (present : 0 < (Finset.univ.filter (fun i ↦ f i = k)).card) :
    ((∀ j, k < j → x k < x j) → ∃ i, f i = k ∧ UnitaryWeight.RaiseStrict (x ∘ f) i) ∧
    ((∀ j, j < k → x j < x k) → ∃ i, f i = k ∧ UnitaryWeight.LowerStrict (x ∘ f) i) := by
  let S := Finset.univ.filter (fun i ↦ f i = k)
  have hS : S.Nonempty := Finset.card_pos.mp present
  constructor
  · intro h
    have hi := (Finset.mem_filter.mp (S.min'_mem hS)).2
    refine ⟨_, hi, fun u hu ↦ ?_⟩
    simp only [Function.comp_apply, hi]
    apply h
    exact lt_of_le_of_ne (hi ▸ hf hu.le : k ≤ f u) fun e ↦
      hu.not_ge (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm⟩))
  · intro h
    have hi := (Finset.mem_filter.mp (S.max'_mem hS)).2
    refine ⟨_, hi, fun u hu ↦ ?_⟩
    simp only [Function.comp_apply, hi]
    apply h
    exact lt_of_le_of_ne (hi ▸ hf hu.le : f u ≤ k) fun e ↦
      hu.not_ge (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))

private theorem top_ends (hd : d.IsValid) (k : Fin d.length) (h : 0 < (d.block k).topSize) :
    (d.Above true k → ∃ i, d.topBlock i = k ∧ UnitaryWeight.RaiseStrict d.lowestWeight.top i) ∧
    (d.Below true k → ∃ i, d.topBlock i = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.top i) :=
  row_ends d.topBlock hd.2.2.2.2.1 (d.entry true) k (by rwa [hd.2.2.1])

private theorem bottom_ends (hd : d.IsValid) (k : Fin d.length) (h : 0 < (d.block k).bottomSize) :
    (d.Above false k → ∃ i, d.bottomBlock i = k ∧ UnitaryWeight.RaiseStrict d.lowestWeight.bottom i) ∧
    (d.Below false k → ∃ i, d.bottomBlock i = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.bottom i) :=
  row_ends d.bottomBlock hd.2.2.2.2.2.1 (d.entry false) k (by rwa [hd.2.2.2.1])

theorem coordinates (hd : d.IsValid) (free : d.Free a b r) :
    ∃ i j, d.IsChainDirection a b (direction r) i j ∧
      d.lowestWeight.DirectionalStrict (direction r) i j := by
  rcases free with ⟨up, dn, larger, smaller⟩
  cases r
  · obtain ⟨i, hi, si⟩ := (d.top_ends hd a dn).2 smaller
    obtain ⟨j, hj, sj⟩ := (d.bottom_ends hd b up).1 larger
    exact ⟨i, j, ⟨hi, hj⟩, si, sj⟩
  · obtain ⟨i, hi, si⟩ := (d.top_ends hd b up).1 larger
    obtain ⟨j, hj, sj⟩ := (d.bottom_ends hd a dn).2 smaller
    exact ⟨i, j, ⟨hi, hj⟩, si, sj⟩

def LowerAt (k : Fin d.length) (ε : UnitaryDirection) : Prop :=
  match ε with
  | .plus => ∃ j, d.bottomBlock j = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.bottom j
  | .minus => ∃ i, d.topBlock i = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.top i

theorem some_lower (hd : d.IsValid) (hit : Paired (d.block k)) :
    ∃ ε, d.LowerAt k ε := by
  rcases d.one_below hd k with top | bot
  · exact ⟨.minus, (d.top_ends hd k hit.1).2 top⟩
  · exact ⟨.plus, (d.bottom_ends hd k hit.2).2 bot⟩

theorem lower_at_first (hd : d.IsValid) (hit : Paired (d.block k)) (first : k.val = 0)
    (ε : UnitaryDirection) : d.LowerAt k ε := by
  cases ε
  · exact (d.bottom_ends hd k hit.2).2 fun j hj ↦ by omega
  · exact (d.top_ends hd k hit.1).2 fun j hj ↦ by omega

theorem strictBelow_of_lower (hd : d.IsValid) (r : Bool) (free : d.LowerAt k (direction r)) :
    d.Below (!r) k := by
  intro t ht
  by_cases h : blockRowSize (!r) (d.block t) = 0
  · exact (d.size_pos hd _ _ h).2 _ ht
  have pos := Nat.pos_of_ne_zero h
  cases r
  · obtain ⟨i, hi, si⟩ := free
    change 0 < (d.block t).topSize at pos
    rw [← hd.2.2.1] at pos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp pos
    have eq := (Finset.mem_filter.mp hj).2
    rw [← hi, ← eq]
    exact si j (lt_of_not_ge fun hji ↦ ht.not_ge (by simpa [hi, eq] using hd.2.2.2.2.1 hji))
  · obtain ⟨i, hi, si⟩ := free
    change 0 < (d.block t).bottomSize at pos
    rw [← hd.2.2.2.1] at pos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp pos
    have eq := (Finset.mem_filter.mp hj).2
    rw [← hi, ← eq]
    exact si j (lt_of_not_ge fun hji ↦ ht.not_ge (by simpa [hi, eq] using hd.2.2.2.2.2.1 hji))

theorem semispherical_of_flat (ab : a ≤ b) (flat : d.Flat a b r) :
    d.IsSemisphericalOn a b (direction r) := by
  refine ⟨ab, ?_⟩
  cases r
  · exact fun i j hi hi' hj hj' ↦ (flat (d.bottomBlock i) hi hi').trans
      (flat (d.bottomBlock j) hj hj').symm
  · exact fun i j hi hi' hj hj' ↦ (flat (d.topBlock i) hi hi').trans
      (flat (d.topBlock j) hj hj').symm

theorem flat_tail (ka : k ≤ a) (flat : d.Flat k b r) : d.Flat a b r :=
  fun t at' tb ↦ (flat t (ka.trans at') tb).trans (flat a ka (at'.trans tb)).symm

theorem flat_single (k : Fin d.length) (r : Bool) : d.Flat k k r :=
  fun _ kt tk ↦ congrArg _ (le_antisymm tk kt)

/-- Unless the interval is a singleton, every unpaired coordinate is
in the raised row. -/
theorem flat_sizes (hd : d.IsValid) (ab : a < b) (flat : d.Flat a b r) :
    ∀ t, a ≤ t → t ≤ b → blockRowSize (!r) (d.block t) ≤ blockRowSize r (d.block t) := by
  intro t at' tb
  by_contra! bad
  have h := d.heavy hd bad
  rcases at'.eq_or_lt with e | lt
  · subst t
    exact (h.2 b ab).ne (flat b ab.le le_rfl).symm
  · exact (h.1 a lt).ne (flat t at' tb).symm

theorem exterior_interval (hd : d.IsValid) {h : ℝ} (reach : d.Reaches k h)
    (free : d.Below (!r) k) :
    ∃ a b, k ≤ a ∧ a ≤ b ∧ d.Reaches a h ∧ d.Flat k b r ∧ d.Free a b r ∧
      ∀ t, a < t → t ≤ b → ¬d.Reaches t h := by
  let S := Finset.univ.filter fun t ↦ d.entry r t = d.entry r k
  have hk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let b := S.max' ⟨k, hk⟩
  have kb : k ≤ b := S.le_max' k hk
  have eq : d.entry r b = d.entry r k := (Finset.mem_filter.mp (S.max'_mem _)).2
  have flat : d.Flat k b r := fun t kt tb ↦ le_antisymm
    ((d.entry_mono hd r tb).trans_eq eq) (d.entry_mono hd r kt)
  let T := Finset.univ.filter fun t ↦ k ≤ t ∧ t ≤ b ∧ d.Reaches t h
  have ne : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, kb, reach⟩⟩
  let a := T.max' ne
  obtain ⟨ka, ab, ha⟩ := (Finset.mem_filter.mp (T.max'_mem ne)).2
  refine ⟨a, b, ka, ab, ha, flat, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases kb.eq_or_lt with e | lt
    · rw [← e]
      cases r
      · exact (paired_of_reaches reach).2
      · exact (paired_of_reaches reach).1
    · exact Nat.pos_of_ne_zero fun z ↦ ((d.size_pos hd r b z).1 k lt).ne eq.symm
  · cases r
    · exact (paired_of_reaches ha).1
    · exact (paired_of_reaches ha).2
  · intro j hj
    exact lt_of_le_of_ne (d.entry_mono hd r hj.le) fun e ↦ hj.not_ge
      (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm.trans eq⟩))
  · intro j hj
    rcases lt_or_ge j k with lt | le
    · exact (free j lt).trans_le (d.entry_mono hd (!r) ka)
    · have strict : (d.block j).content < (d.block a).content := hd.2.1 hj
      linarith [d.entry_sum r j, d.entry_sum r a, flat j le (hj.le.trans ab), flat a ka ab]
  · intro t ht tb hit
    exact ht.not_ge (T.le_max' t (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ka.trans ht.le, tb, hit⟩))

private theorem inward_free (hd : d.IsValid)
    (par : (d.block k).shape = (if r then .parallelogramMinus else .parallelogramPlus)) :
    d.Free k k r := by
  have pos := paired_of_fits (hd.1 k) (r := r) (Or.inr par)
  have size := (hd.1 k).2.1
  refine ⟨by cases r <;> first | exact pos.1 | exact pos.2,
    by cases r <;> first | exact pos.1 | exact pos.2,
    d.strict_upper hd ?_, d.strict_lower hd ?_⟩
  all_goals
    cases r <;> simp only [Bool.false_eq_true, if_false, if_true] at par <;>
      simp only [par] at size <;>
      norm_num [blockRowImbalance, blockRowOrientation, blockRowSize, size, par,
        UnitaryBlock.orientationOffset]

private theorem interior_shape (hd : d.IsValid) {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h)
    (lo : ℓ < (d.block k).content) (hi : (d.block k).content < h) :
    (d.block k).shape = .rectangle ∨
      ∃ r : Bool, (d.block k).shape = (if r then .parallelogramMinus else .parallelogramPlus) := by
  have same : (d.block k).topSize = (d.block k).bottomSize := by
    by_contra ne
    exact (gap.2 _ ⟨k, Or.inr ⟨ne, rfl⟩⟩).elim lo.not_ge hi.not_ge
  have hs := (hd.1 k).2.1
  cases e : (d.block k).shape with
  | rectangle => exact Or.inl rfl
  | parallelogramPlus => exact Or.inr ⟨false, rfl⟩
  | parallelogramMinus => exact Or.inr ⟨true, rfl⟩
  | trapezoid => simp [e, same] at hs

private theorem rect_zero (hd : d.IsValid) (r : Bool)
    (rect : (d.block k).shape = .rectangle) :
    blockRowImbalance r (d.block k) = 0 ∧ blockRowOrientation r (d.block k) = 0 := by
  have hs := (hd.1 k).2.1
  simp only [rect] at hs
  cases r <;> simp [blockRowImbalance, blockRowSize, blockRowOrientation,
    UnitaryBlock.orientationOffset, rect, hs]

/-- If the two directions of a rectangle fail, both neighbours are
within half a unit. At least one belongs to the open gap. -/
theorem interior_block (hd : d.IsValid) {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h)
    (lo : ℓ < (d.block k).content) (hi : (d.block k).content < h) :
    ∃ (t : Fin d.length) (r : Bool), (t.val ≤ k.val + 1 ∧ k.val ≤ t.val + 1) ∧
      ℓ < (d.block t).content ∧ (d.block t).content < h ∧ Fits (d.block t) r ∧ d.Free t t r := by
  have inward (t : Fin d.length) (l : ℓ < (d.block t).content) (u : (d.block t).content < h)
      (ne : (d.block t).shape ≠ .rectangle) : ∃ r, Fits (d.block t) r ∧ d.Free t t r := by
    obtain ⟨r, hr⟩ := (d.interior_shape hd gap l u).resolve_left ne
    exact ⟨r, Or.inr hr, d.inward_free hd hr⟩
  by_cases rect : (d.block k).shape = .rectangle
  swap
  · obtain ⟨r, hr⟩ := inward k lo hi rect
    exact ⟨k, r, by omega, lo, hi, hr⟩
  have pair := paired_of_fits (hd.1 k) (r := true) (Or.inl rect)
  by_cases ok : ∃ r, d.Free k k r
  · obtain ⟨r, hr⟩ := ok
    exact ⟨k, r, by omega, lo, hi, Or.inl rect, hr⟩
  have blocked : (¬d.Below true k ∧ ¬d.Above true k) ∨
      (¬d.Below false k ∧ ¬d.Above false k) := by
    have plus : ¬ (d.Above true k ∧ d.Below false k) :=
      fun s ↦ ok ⟨true, pair.1, pair.2, s⟩
    have minus : ¬ (d.Above false k ∧ d.Below true k) :=
      fun s ↦ ok ⟨false, pair.2, pair.1, s⟩
    have below := d.one_below hd k
    have above := d.one_above hd k
    tauto
  obtain ⟨r, dn, up⟩ : ∃ r, ¬d.Below r k ∧ ¬d.Above r k :=
    blocked.elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  obtain ⟨a, ak, ea⟩ := d.below_tie hd dn
  obtain ⟨b, kb, eb⟩ := d.above_tie hd up
  have l : (d.block a).content < (d.block k).content := hd.2.1 (show a < k by omega)
  have u : (d.block k).content < (d.block b).content := hd.2.1 (show k < b by omega)
  have sa := d.entry_step r ak
  have sb := d.entry_step r kb
  obtain ⟨z, z'⟩ := d.rect_zero hd r rect
  by_cases ha : ℓ < (d.block a).content
  · obtain ⟨r', hr⟩ := inward a ha (l.trans hi) fun ra ↦ by
      obtain ⟨w, w'⟩ := d.rect_zero hd r ra
      linarith
    exact ⟨a, r', by omega, ha, l.trans hi, hr⟩
  · have hb : (d.block b).content < h := by
      linarith [gap.1, (blockRowImbalance_endpoints _ (hd.1 a) r).2,
        (blockRowImbalance_endpoints _ (hd.1 b) r).1]
    obtain ⟨r', hr⟩ := inward b (lo.trans u) hb fun rb ↦ by
      obtain ⟨w, w'⟩ := d.rect_zero hd r rb
      linarith
    exact ⟨b, r', by omega, lo.trans u, hb, hr⟩

end ClassicalFPP.UnitaryBlockDatum
