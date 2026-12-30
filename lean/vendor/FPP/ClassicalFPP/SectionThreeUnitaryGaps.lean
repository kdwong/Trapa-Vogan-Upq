import ClassicalFPP.SectionThreeUnitaryRows

noncomputable section
open scoped Classical
namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q) {a b k : Fin d.length} {ℓ h : ℝ}

theorem interior_exponents (hd : d.IsValid) (gap : d.AvoidsGap ℓ h)
    (lo : ℓ < (d.block k).content) (hi : (d.block k).content < h) :
    ∀ i, 1/2 < (d.block k).exponent i := by
  intro i
  have hx := (hd.1 k).2.2.2 i
  have u := gap.2 _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩
  have l := gap.2 _ ⟨k, Or.inl ⟨i, Or.inr rfl⟩⟩
  rcases u with u | u <;> rcases l with l | l <;> linarith [gap.1]

theorem reaches_of_mem (hd : d.IsValid) (width : 1 < h - ℓ)
    (low : ∀ k, (d.block k).content ≤ ℓ) (mem : h ∈ d.spectrum) :
    ∃ k, d.Reaches k h := by
  obtain ⟨k, ⟨i, hi | hi⟩ | ⟨_, hi⟩⟩ := mem
  · exact ⟨k, i, hi.le⟩
  · exact ⟨k, i, by linarith [(hd.1 k).2.2.2 i]⟩
  · linarith [low k]

theorem center_cases (hd : d.IsValid) (hc : d.IsFundamental) (width : 1 < h - ℓ) :
    (∃ k, ℓ < (d.block k).content ∧ (d.block k).content < h) ∨
    (∀ k, (d.block k).content ≤ ℓ) ∨ ∀ k, h ≤ (d.block k).content := by
  by_cases inside : ∃ k, ℓ < (d.block k).content ∧ (d.block k).content < h
  · exact Or.inl inside
  right
  by_cases all : ∀ k, h ≤ (d.block k).content
  · exact Or.inr all
  push Not at all
  obtain ⟨i, hi⟩ := all
  let S := Finset.univ.filter fun k ↦ (d.block k).content < h
  have ne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let t := S.max' ne
  have ht : (d.block t).content < h := (Finset.mem_filter.mp (S.max'_mem ne)).2
  have low : (d.block t).content ≤ ℓ := le_of_not_gt fun e ↦ inside ⟨t, e, ht⟩
  left
  intro k
  by_cases le : k ≤ t
  · exact (hd.2.1.monotone le).trans low
  · let j : Fin d.length := ⟨t.val + 1, by omega⟩
    have hj : (d.block j).content < h := by linarith [hc.2 t j rfl]
    have : j ≤ t := S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    exact (Nat.not_succ_le_self t.val this).elim

theorem free_single (one : d.length = 1) (pair : Paired (d.block k))
    (r : Bool) : d.Free k k r := by
  refine ⟨?_, ?_, fun j hj ↦ by omega, fun j hj ↦ by omega⟩ <;>
    cases r <;> first | exact pair.1 | exact pair.2

theorem fundamental_single (one : d.length = 1) : d.IsFundamental :=
  ⟨by omega, fun i j hij ↦ by omega⟩

theorem single_alternatives (hd : d.IsValid) (one : d.length = 1)
    (exp : d.ParallelogramExponents k) :
    (∀ i, 1/2 < (d.block k).exponent i) ∨
      ∃ ℓ h, d.AvoidsGap ℓ h ∧ (∀ t, (d.block t).content ≤ ℓ) ∧ d.Reaches k h := by
  rcases exp with all | ⟨H, ne, large, sep⟩
  · exact Or.inl all
  by_cases full : H = Finset.univ
  · exact Or.inl fun i ↦ by linarith [large i (full.symm ▸ Finset.mem_univ i)]
  have outside : Hᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using full)
  let x := (d.block k).exponent
  obtain ⟨i, hi, small⟩ := H.exists_min_image x ne
  obtain ⟨j, hj, big⟩ := (Hᶜ).exists_max_image x outside
  let c := (d.block k).content
  have pos : 0 ≤ x j := (hd.1 k).2.2.2 j
  have dist : 1 < x i - x j := sep i hi j (Finset.mem_compl.mp hj)
  refine Or.inr ⟨c + x j, c + x i, ⟨by linarith, ?_⟩, ?_, i, le_rfl⟩
  · rintro y ⟨t, ht⟩
    have eq : t = k := by omega
    subst t
    rcases ht with ⟨m, rfl | rfl⟩ | ⟨_, rfl⟩
    · by_cases hm : m ∈ H
      · exact Or.inr (add_le_add_right (small m hm) _)
      · exact Or.inl (add_le_add_right (big m (Finset.mem_compl.mpr hm)) _)
    · exact Or.inl (sub_le_self _ ((hd.1 k).2.2.2 m) |>.trans (le_add_of_nonneg_right pos))
    · exact Or.inl (le_add_of_nonneg_right pos)
  · intro t
    rw [show t = k by omega]
    exact le_add_of_nonneg_right pos

private theorem pos_first {n : ℕ} {f : Fin n → ℝ} {i : Fin n}
    (strict : UnitaryWeight.RaiseStrict f i) (eq : ∀ j, f j = f i) : i.val = 0 := by
  by_contra hn
  let j : Fin n := ⟨0, by omega⟩
  exact (strict j (show 0 < i.val by omega)).ne (eq j).symm

theorem single_last (one : d.length = 1) {i : Fin p}
    (strict : UnitaryWeight.LowerStrict d.lowestWeight.top i) : i.val + 1 = p := by
  by_contra hn
  let j : Fin p := ⟨i.val + 1, by omega⟩
  apply (strict j (Nat.lt_succ_self i.val)).ne
  simp only [lowestWeight, show d.topBlock j = d.topBlock i by omega]

theorem single_first (one : d.length = 1) {j : Fin q}
    (strict : UnitaryWeight.RaiseStrict d.lowestWeight.bottom j) : j.val = 0 :=
  pos_first strict fun i ↦ by simp only [lowestWeight, show d.bottomBlock i = d.bottomBlock j by omega]

theorem end_of_constant_row {ε : UnitaryDirection} {i : Fin p} {j : Fin q}
    (first : a.val = 0) (last : b.val + 1 = d.length) (semi : d.IsSemisphericalOn a b ε)
    (strict : d.lowestWeight.DirectionalStrict ε i j) :
    match ε with
    | .plus => i.val = 0 ∧ ∀ j', j < j' → d.lowestWeight.bottom j' < d.lowestWeight.bottom j
    | .minus => j.val = 0 ∧ ∀ i', i < i' → d.lowestWeight.top i' < d.lowestWeight.top i := by
  obtain ⟨_, flat⟩ := semi
  cases ε
  · exact ⟨pos_first strict.1 fun x ↦ flat x i (by omega) (by omega) (by omega) (by omega), strict.2⟩
  · exact ⟨pos_first strict.2 fun x ↦ flat x j (by omega) (by omega) (by omega) (by omega), strict.1⟩

/-- The contragredient reverses the ordered blocks and both compact rows. -/
def dual : UnitaryBlockDatum p q where
  length := d.length
  block k := { (d.block k.rev).reversed with twiceContent := -(d.block k.rev).twiceContent }
  topBlock i := (d.topBlock i.rev).rev
  bottomBlock j := (d.bottomBlock j.rev).rev

def contragredient (μ : UnitaryWeight p q) : UnitaryWeight p q :=
  ⟨fun i ↦ -μ.top i.rev, fun j ↦ -μ.bottom j.rev⟩

def opposite : UnitaryDirection → UnitaryDirection
  | .plus => .minus
  | .minus => .plus

theorem opposite_opposite (ε) : opposite (opposite ε) = ε := by cases ε <;> rfl

theorem dual_shift (μ : UnitaryWeight p q) (ε : UnitaryDirection) (i : Fin p) (j : Fin q) :
    contragredient (μ.shift ε i j) = (contragredient μ).shift (opposite ε) i.rev j.rev := by
  cases ε <;> simp only [opposite, contragredient, UnitaryWeight.shift, Fin.rev_eq_iff,
    UnitaryWeight.mk.injEq] <;> constructor <;> funext x <;> split_ifs <;> first | contradiction | ring

theorem dual_content (t : Fin d.length) :
    (d.dual.block t).content = -(d.block t.rev).content := by
  simp [dual, UnitaryBlock.content, neg_div]

private theorem rev_sum {n : ℕ} (f : Fin n → ℝ) :
    (∑ j, f j) = ∑ j : Fin n, f j.rev := (Equiv.sum_comp Fin.revPerm f).symm

private theorem skew_rev {n : ℕ} (f : Fin n → ℝ) (t : Fin n) :
    UnitaryRows.orderedSkewSum (fun j ↦ f j.rev) t.rev = -UnitaryRows.orderedSkewSum f t := by
  unfold UnitaryRows.orderedSkewSum
  conv_lhs => lhs; rw [rev_sum]
  conv_lhs => rhs; rw [rev_sum]
  simp only [Fin.rev_rev, Fin.rev_lt_rev, neg_sub]

theorem dual_lowest : d.dual.lowestWeight = contragredient d.lowestWeight := by
  have row (r : Bool) (t : Fin d.length) : d.dual.entry r t.rev = -d.entry r t := by
    have orient (B : UnitaryBlock) : B.reversed.orientationOffset = -B.orientationOffset := by
      cases e : B.shape <;> simp [UnitaryBlock.reversed, UnitaryBlock.orientationOffset, e]
    have rho : d.dual.rhoRadical t.rev = -d.rhoRadical t := by
      unfold rhoRadical
      rw [← sub_div, ← sub_div, ← neg_div]
      exact congrArg (· / 2) (skew_rev
        (fun j ↦ (d.block j).topSize + ((d.block j).bottomSize : ℝ)) t)
    have nc : d.dual.noncompactShift r t.rev = -d.noncompactShift r t :=
      skew_rev (fun j ↦ ((if r then (d.block j).bottomSize else (d.block j).topSize : ℕ) : ℝ)) t
    have off : (d.dual.block t.rev).orientationOffset = -(d.block t).orientationOffset := by
      change (d.block t.rev.rev).reversed.orientationOffset = _
      rw [Fin.rev_rev, orient]
    simp only [entry, d.dual_content, Fin.rev_rev, off, rho, nc]
    split <;> ring
  exact congrArg₂ UnitaryWeight.mk (funext fun i ↦ row true (d.topBlock i.rev))
    (funext fun j ↦ row false (d.bottomBlock j.rev))

theorem strict_of_dual {ε : UnitaryDirection} {i : Fin p} {j : Fin q}
    (hs : d.dual.lowestWeight.DirectionalStrict ε i j) :
    d.lowestWeight.DirectionalStrict (opposite ε) i.rev j.rev := by
  rw [d.dual_lowest] at hs
  cases ε <;> simp only [UnitaryWeight.DirectionalStrict, opposite, UnitaryWeight.RaiseStrict,
    UnitaryWeight.LowerStrict, contragredient, neg_lt_neg_iff] at hs ⊢ <;>
    constructor <;> intro x hx
  all_goals first
    | simpa only [Fin.rev_rev] using hs.1 x.rev (by simpa only [Fin.lt_rev_iff, Fin.rev_lt_iff] using hx)
    | simpa only [Fin.rev_rev] using hs.2 x.rev (by simpa only [Fin.lt_rev_iff, Fin.rev_lt_iff] using hx)

private theorem rev_card {n m : ℕ} (f : Fin n → Fin m) (k : Fin m) :
    (Finset.univ.filter fun i : Fin n ↦ (f i.rev).rev = k).card =
      (Finset.univ.filter fun i ↦ f i = k.rev).card := by
  simp only [Finset.card_filter, Fin.rev_eq_iff]
  exact Equiv.sum_comp Fin.revPerm (fun i ↦ if f i = k.rev then 1 else 0)

theorem dual_valid (hd : d.IsValid) : d.dual.IsValid := by
  obtain ⟨valid, mono, top, bot, t, b, mt, mb, it, ib⟩ := hd
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, fun k ↦ (rev_card d.topBlock k).trans (top k.rev),
    fun k ↦ (rev_card d.bottomBlock k).trans (bot k.rev),
    fun i j hij ↦ Fin.rev_le_rev.mpr (t (Fin.rev_le_rev.mpr hij)),
    fun i j hij ↦ Fin.rev_le_rev.mpr (b (Fin.rev_le_rev.mpr hij)), ?_⟩
  · change Fin d.length at j
    cases e : (d.block j.rev).shape <;>
      simpa only [dual, UnitaryBlock.IsValid, UnitaryBlock.reversed, e] using! valid j.rev
  · change (d.dual.block (i : Fin d.length)).content < (d.dual.block (j : Fin d.length)).content
    rw [d.dual_content i, d.dual_content j]
    exact neg_lt_neg (mono (Fin.rev_lt_rev.mpr hij))
  · rw [d.dual_lowest]
    refine ⟨fun i j h ↦ neg_le_neg (mt (Fin.rev_le_rev.mpr h)),
      fun i j h ↦ neg_le_neg (mb (Fin.rev_le_rev.mpr h)), ?_, ?_⟩
    · intro i
      obtain ⟨z, e⟩ := it i.rev
      exact ⟨-z, by simp [contragredient, e]⟩
    · intro j
      obtain ⟨z, e⟩ := ib j.rev
      exact ⟨-z, by simp [contragredient, e]⟩

private theorem dual_mem (x : ℝ) : x ∈ d.dual.spectrum ↔ -x ∈ d.spectrum := by
  have swap (c y : ℝ) : (x = -c + y ∨ x = -c - y) ↔ (-x = c + y ∨ -x = c - y) := by
    constructor <;> rintro (h | h) <;> first | left; linarith | right; linarith
  unfold spectrum
  simp only [Set.mem_ofPred_eq]
  refine Equiv.exists_congr Fin.revPerm fun k ↦ ?_
  rw [d.dual_content k]
  simp only [swap, neg_eq_iff_eq_neg]
  rfl

theorem dual_gap (hd : d.IsValid) (hc : d.IsFundamental) (gap : d.AvoidsGap ℓ h)
    (high : ∀ k, h ≤ (d.block k).content) (left : ℓ ∈ d.spectrum) :
    d.dual.IsValid ∧ d.dual.IsFundamental ∧ d.dual.AvoidsGap (-h) (-ℓ) ∧
      (∀ k, (d.dual.block k).content ≤ -h) ∧ -ℓ ∈ d.dual.spectrum := by
  refine ⟨d.dual_valid hd, ⟨hc.1, ?_⟩, ⟨by linarith [gap.1], ?_⟩, ?_, ?_⟩
  · intro i j hij
    rw [d.dual_content j, d.dual_content i, neg_sub_neg]
    exact hc.2 j.rev i.rev (by simp only [Fin.val_rev]; omega)
  · intro x hx
    rcases gap.2 _ ((d.dual_mem x).mp hx) with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · intro k
    rw [d.dual_content k]
    exact neg_le_neg (high _)
  · simpa only [d.dual_mem, neg_neg] using left

end ClassicalFPP.UnitaryBlockDatum
