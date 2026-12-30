import ClassicalFPP.SymplecticSpectralGap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

noncomputable section

open scoped BigOperators

namespace ClassicalFPP

/-- The correction at each adjacent pair of equal absolute sites. -/
private def splitSymplecticHalfTie {n : ℕ} (b : Fin (n + 1) → ℕ) (i : Fin n) : ℝ :=
  if b i.castSucc = b i.succ then 1 / 2 else 0

/-- The shifted site before imposing the inequalities of the dominant chamber. -/
private def shiftedSite {n : ℕ} (b : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℝ :=
  (b i : ℝ) - (n + 1) + i.val

/-- Averaging adjacent equal-site pairs and truncating at zero. -/
def splitSymplecticSiteProjection {n : ℕ} (b : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℝ :=
  max 0 (shiftedSite b i + Fin.snoc (α := fun _ ↦ ℝ) (splitSymplecticHalfTie b) 0 i -
    Fin.cons (α := fun _ ↦ ℝ) 0 (splitSymplecticHalfTie b) i)

/-- For antitone integral sites with two-step spacing, the averaged and
truncated vector lies in the dominant chamber and is the Euclidean projection
of the shifted sites onto that chamber. -/
theorem splitSymplecticSiteProjection_spec {n : ℕ} (b : Fin (n + 1) → ℕ)
    (hb : Antitone b) (hgap : ∀ i j : Fin (n + 1), i.val + 2 ≤ j.val → b j + 2 ≤ b i) :
    let p := splitSymplecticSiteProjection b
    Antitone p ∧ (∀ i, 0 ≤ p i) ∧
      ∀ y : Fin (n + 1) → ℝ, Antitone y → (∀ i, 0 ≤ y i) →
        (∑ i, (p i - ((b i : ℝ) - (n + 1) + i.val)) ^ 2) + (∑ i, (y i - p i) ^ 2) ≤
          ∑ i, (y i - ((b i : ℝ) - (n + 1) + i.val)) ^ 2 := by
  let a := shiftedSite b
  let t := splitSymplecticHalfTie b
  let L : Fin (n + 1) → ℝ := Fin.snoc t 0
  let R : Fin (n + 1) → ℝ := Fin.cons 0 t
  let g := fun i ↦ a i + L i - R i
  let p := fun i ↦ max 0 (g i)
  have ha (i : Fin n) : a i.succ = a i.castSucc + 1 + (b i.succ : ℝ) - b i.castSucc := by
    simp only [a, shiftedSite, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
    ring
  have ht (i : Fin n) : 0 ≤ t i ∧ t i ≤ 1 / 2 := by
    dsimp [t, splitSymplecticHalfTie]
    split <;> norm_num
  have hL₀ (i : Fin n) : L i.castSucc = t i := Fin.snoc_castSucc _ _ _
  have hR₀ (i : Fin n) : R i.succ = t i := Fin.cons_succ _ _ _
  have hL₁ (i : Fin n) : L i.succ ≤ 1 / 2 :=
    Fin.lastCases (by norm_num [L]) (fun j ↦ by simpa only [hL₀] using (ht j).2) i.succ
  have hR₁ (i : Fin n) : R i.castSucc ≤ 1 / 2 :=
    Fin.cases (by norm_num [R]) (fun j ↦ by simpa only [hR₀] using (ht j).2) i.castSucc
  have hL (i : Fin n) (h : b i.castSucc < b i.succ + 2) : L i.succ = 0 := by
    by_cases he : i.succ = Fin.last n
    · rw [he]; exact Fin.snoc_last _ _
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr he
    rw [← hj, hL₀]
    apply if_neg
    intro htie
    have hd := hgap i.castSucc j.succ (by
      have hj' := congrArg Fin.val hj
      simp only [Fin.val_castSucc, Fin.val_succ] at hj' ⊢
      omega)
    rw [← htie, hj] at hd
    omega
  have hR (i : Fin n) (h : b i.castSucc < b i.succ + 2) : R i.castSucc = 0 := by
    by_cases he : i.castSucc = 0
    · rw [he]; exact Fin.cons_zero _ _
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr he
    rw [← hj, hR₀]
    apply if_neg
    intro htie
    have hd := hgap j.castSucc i.succ (by
      have hj' := congrArg Fin.val hj
      simp only [Fin.val_castSucc, Fin.val_succ] at hj' ⊢
      omega)
    rw [htie, hj] at hd
    omega
  have hEq (i : Fin n) (he : b i.castSucc = b i.succ) : g i.succ = g i.castSucc := by
    have h : b i.castSucc < b i.succ + 2 := by omega
    have hti : t i = 1 / 2 := if_pos he
    dsimp only [g]
    rw [hL i h, hR i h, hL₀, hR₀, hti]
    linarith [ha i, congrArg (fun x : ℕ ↦ (x : ℝ)) he]
  have hg : Antitone g := Fin.antitone_iff_succ_le.mpr fun i ↦ by
    by_cases he : b i.castSucc = b i.succ
    · exact (hEq i he).le
    have hm := hb (Fin.castSucc_le_succ i)
    by_cases h : b i.castSucc < b i.succ + 2
    · have hd : (b i.succ : ℝ) + 1 ≤ b i.castSucc := by
        exact_mod_cast (show b i.succ + 1 ≤ b i.castSucc by omega)
      have hti : t i = 0 := if_neg he
      dsimp only [g]
      rw [hL i h, hR i h, hL₀, hR₀, hti]
      linarith [ha i]
    · have hd : (b i.succ : ℝ) + 2 ≤ b i.castSucc := by
        exact_mod_cast (Nat.le_of_not_gt h)
      dsimp only [g]
      rw [hL₀, hR₀]
      linarith [ha i, (ht i).1, hL₁ i, hR₁ i]
  change Antitone p ∧ (∀ i, 0 ≤ p i) ∧
    ∀ y : Fin (n + 1) → ℝ, Antitone y → (∀ i, 0 ≤ y i) →
      (∑ i, (p i - a i) ^ 2) + (∑ i, (y i - p i) ^ 2) ≤ ∑ i, (y i - a i) ^ 2
  refine ⟨fun i j hij ↦ max_le_max_left 0 (hg hij), fun i ↦ le_max_left _ _, ?_⟩
  intro y hy hy₀
  let v := fun i ↦ y i - p i
  have hpair : (∑ i, (R i - L i) * v i) ≤ 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ (fun i ↦ R i * v i), Fin.sum_univ_castSucc (fun i ↦ L i * v i)]
    simp only [hR₀, hL₀, show R 0 = 0 from Fin.cons_zero _ _,
      show L (Fin.last n) = 0 from Fin.snoc_last _ _, zero_mul, zero_add, add_zero]
    apply sub_nonpos.mpr
    apply Finset.sum_le_sum
    intro i _
    by_cases he : b i.castSucc = b i.succ
    · apply mul_le_mul_of_nonneg_left ?_ (ht i).1
      dsimp only [v, p]
      rw [hEq i he]
      exact sub_le_sub_right (hy (Fin.castSucc_le_succ i)) _
    · simp only [show t i = 0 from if_neg he, zero_mul, le_rfl]
  have htr (i : Fin (n + 1)) : (g i - p i) * v i ≤ 0 := by
    by_cases hi : 0 ≤ g i
    · simp [p, max_eq_right hi]
    · have hg₀ := le_of_not_ge hi
      simp only [v, p, max_eq_left hg₀, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hg₀ (hy₀ i)
  have hv : (∑ i, (a i - p i) * v i) ≤ 0 := by
    calc
      _ = ∑ i, ((R i - L i) * v i + (g i - p i) * v i) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [g]; ring
      _ ≤ 0 := by rw [Finset.sum_add_distrib]; exact add_nonpos hpair (Finset.sum_nonpos fun i _ ↦ htr i)
  have hs : (∑ i, (y i - a i) ^ 2) =
      (∑ i, (p i - a i) ^ 2) + (∑ i, v i ^ 2) - 2 * ∑ i, (a i - p i) * v i := by
    calc
      _ = ∑ i, ((p i - a i) ^ 2 + v i ^ 2 - 2 * ((a i - p i) * v i)) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [v]; ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  change (∑ i, (p i - a i) ^ 2) + (∑ i, v i ^ 2) ≤ _
  linarith


/-- The projected coordinate is the truncated content expressed in terms of
the number of smaller absolute sites and the multiplicity of its own site. -/
theorem splitSymplecticSiteProjection_eq_content {n : ℕ} (b : Fin (n + 1) → ℕ)
    (hb : Antitone b) (hgap : ∀ i j : Fin (n + 1), i.val + 2 ≤ j.val → b j + 2 ≤ b i)
    (i : Fin (n + 1)) :
    splitSymplecticSiteProjection b i =
      splitSymplecticContent ((Finset.univ : Finset (Fin (n + 1))).val.map b) (b i) := by
  let s : Finset (Fin (n + 1)) := Finset.univ
  let sites := s.val.map b
  let after (j : Fin (n + 1)) := s.filter (fun k ↦ j < k ∧ b j = b k)
  let before (j : Fin (n + 1)) := s.filter (fun k ↦ k < j ∧ b j = b k)
  let lower := s.filter (fun k ↦ b k < b i)
  let t := splitSymplecticHalfTie b
  let L : Fin (n + 1) → ℝ := Fin.snoc t 0
  let R : Fin (n + 1) → ℝ := Fin.cons 0 t
  have hnext {j k : Fin (n + 1)} (h : j < k) (he : b j = b k) : k.val = j.val + 1 := by
    have hlt : j.val < k.val := h
    by_contra hn
    have hd := hgap j k (by omega)
    omega
  have haCard (j) : ((after j).card : ℝ) = 2 * L j := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have h : after (Fin.last n) = ∅ := by
        ext j
        simp [after, not_lt_of_ge (Fin.le_last j)]
      simp [h, L]
    · have heq (j : Fin (n + 1)) :
          k.castSucc < j ∧ b k.castSucc = b j ↔ j = k.succ ∧ b k.castSucc = b k.succ := by
        constructor
        · rintro ⟨hlt, he⟩
          have h := Fin.ext (show j.val = k.succ.val from hnext hlt he)
          exact ⟨h, h ▸ he⟩
        · rintro ⟨rfl, he⟩
          exact ⟨Fin.castSucc_lt_succ, he⟩
      have h : after k.castSucc = if b k.castSucc = b k.succ then {k.succ} else ∅ := by
        ext j
        simp only [after, s, Finset.mem_filter, Finset.mem_univ, true_and, heq]
        by_cases he : b k.castSucc = b k.succ <;> simp [he]
      rw [h]
      by_cases he : b k.castSucc = b k.succ <;> norm_num [he, L, t, splitSymplecticHalfTie]
  have hbCard (j) : ((before j).card : ℝ) = 2 * R j := by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [before, R]
    · have heq (j : Fin (n + 1)) :
          j < k.succ ∧ b k.succ = b j ↔ j = k.castSucc ∧ b k.castSucc = b k.succ := by
        constructor
        · rintro ⟨hlt, he⟩
          have h : j = k.castSucc := Fin.ext (by
            have hd := hnext hlt he.symm
            simp only [Fin.val_succ, Fin.val_castSucc] at hd ⊢
            omega)
          exact ⟨h, (h ▸ he).symm⟩
        · rintro ⟨rfl, he⟩
          exact ⟨Fin.castSucc_lt_succ, he.symm⟩
      have h : before k.succ = if b k.castSucc = b k.succ then {k.castSucc} else ∅ := by
        ext j
        by_cases he : b k.castSucc = b k.succ <;> simp [before, s, heq, he]
      rw [h]
      by_cases he : b k.castSucc = b k.succ <;> norm_num [he, R, t, splitSymplecticHalfTie]
  have hdis : Disjoint lower (after i) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (Finset.mem_filter.mp h₁).2.ne (Finset.mem_filter.mp h₂).2.2.symm
  have hu : lower ∪ after i = Finset.Ioi i := by
    ext j
    simp only [lower, after, s, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact lt_of_not_ge fun hji ↦ (not_lt_of_ge (hb hji)) h
      · exact h
    · intro h
      rcases (hb h.le).lt_or_eq with hh | hh
      · exact Or.inl hh
      · exact Or.inr ⟨h, hh.symm⟩
  have hlow : lower.card + (after i).card = n - i.val := by
    rw [← Finset.card_union_of_disjoint hdis, hu, Fin.card_Ioi, Nat.add_sub_cancel]
  have hties : s.filter (fun k ↦ b i = b k) = insert i (before i ∪ after i) := by
    ext k
    simp only [before, after, s, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      rcases lt_trichotomy k i with h | rfl | h
      · exact Or.inr (Or.inl ⟨h, he⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨h, he⟩)
    · rintro (rfl | ⟨_, he⟩ | ⟨_, he⟩)
      · rfl
      · exact he
      · exact he
  have hi : i ∉ before i ∪ after i := by simp [before, after]
  have hd : Disjoint (before i) (after i) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (Finset.mem_filter.mp h₁).2.1.asymm (Finset.mem_filter.mp h₂).2.1
  have hcnt : sites.count (b i) = (before i).card + (after i).card + 1 := by
    rw [Multiset.count_eq_card_filter_eq]
    dsimp only [sites]
    rw [Multiset.filter_map, Multiset.card_map]
    change (s.filter (fun k ↦ b i = b k)).card = _
    rw [hties, Finset.card_insert_of_notMem hi, Finset.card_union_of_disjoint hd]
  have hlower : (sites.filter (· < b i)).card = lower.card := by
    dsimp only [sites]
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  have hlower' : (lower.card : ℝ) + (after i).card = (n : ℝ) - i.val := by
    have h := congrArg (fun u : ℕ ↦ (u : ℝ)) hlow
    rw [Nat.cast_add, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)] at h
    exact h
  have htied : ((sites.count (b i) - 1 : ℕ) : ℝ) = (before i).card + (after i).card := by
    rw [hcnt, Nat.add_sub_cancel, Nat.cast_add]
  unfold splitSymplecticSiteProjection
  change max 0 (shiftedSite b i + L i - R i) = splitSymplecticContent sites (b i)
  unfold splitSymplecticContent
  congr 1
  rw [hlower, htied]
  dsimp only [shiftedSite]
  linarith only [hlower', haCard i, hbCard i]

/-- For a dominant integral split symplectic weight, every decreasing
rearrangement of the absolute sites has the required two-step spacing. -/
theorem splitSymplecticAbsoluteSites_two_step_spacing {n : ℕ}
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (e : Fin (n + 1) ≃ Fin (n + 1))
    (hs : Antitone (fun i ↦ (μ (e i) + (n : ℤ) - 2 * (e i).val).natAbs)) :
    let b := fun i ↦ (μ (e i) + (n : ℤ) - 2 * (e i).val).natAbs
    ∀ i j : Fin (n + 1), i.val + 2 ≤ j.val → b j + 2 ≤ b i := by
  let y (i : Fin (n + 1)) : ℤ := μ i + (n : ℤ) - 2 * i.val
  let b (i : Fin (n + 1)) := (y (e i)).natAbs
  change Antitone b at hs
  change ∀ i j : Fin (n + 1), i.val + 2 ≤ j.val → b j + 2 ≤ b i
  have hy {i j : Fin (n + 1)} (h : i < j) : y j + 2 ≤ y i := by
    have hm := hμ h.le
    have hv : i.val < j.val := h
    dsimp only [y]
    omega
  intro i j hij
  apply splitSymplecticSites_two_step_spacing b hs (fun k ↦ decide (0 < y (e k))) ?_ i j hij
  intro k l hkl hrow
  have habs (a : Fin (n + 1)) : (b a : ℤ) = |y (e a)| := Int.natCast_natAbs _
  have hk := habs k
  have hl := habs l
  have hb := hs hkl.le
  have he := lt_or_gt_of_ne (fun h : e k = e l ↦ hkl.ne (e.injective h))
  by_cases hp : 0 < y (e k)
  · have hp' : 0 < y (e l) := of_decide_eq_true (hrow.symm.trans (decide_eq_true hp))
    rw [abs_of_nonneg hp.le] at hk
    rw [abs_of_nonneg hp'.le] at hl
    rcases he with h | h <;> have := hy h <;> omega
  · have hp' : ¬ 0 < y (e l) := fun h ↦ hp (of_decide_eq_true (hrow.trans (decide_eq_true h)))
    rw [abs_of_nonpos (le_of_not_gt hp)] at hk
    rw [abs_of_nonpos (le_of_not_gt hp')] at hl
    rcases he with h | h <;> have := hy h <;> omega

/-- The absolute-site content formula gives the dominant-chamber projection
for a split symplectic dominant integral weight. -/
theorem splitSymplecticContent_projection {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) :
    let y := fun i : Fin (n + 1) ↦ μ i + (n : ℤ) - 2 * i.val
    let sites := (Finset.univ : Finset (Fin (n + 1))).val.map (fun i ↦ (y i).natAbs)
    ∃ e : Equiv.Perm (Fin (n + 1)),
      let b := fun i ↦ (y (e i)).natAbs
      let p := fun i ↦ splitSymplecticContent sites (b i)
      Antitone b ∧ Antitone p ∧ (∀ i, 0 ≤ p i) ∧
        ∀ x : Fin (n + 1) → ℝ, Antitone x → (∀ i, 0 ≤ x i) →
          (∑ i, (p i - ((b i : ℝ) - (n + 1) + i.val)) ^ 2) + (∑ i, (x i - p i) ^ 2) ≤
            ∑ i, (x i - ((b i : ℝ) - (n + 1) + i.val)) ^ 2 := by
  intro y sites
  let f (i : Fin (n + 1)) := (y i).natAbs
  let e := Tuple.sort (α := OrderDual ℕ) f
  let b := f ∘ e
  have hb : Antitone b := Tuple.monotone_sort (α := OrderDual ℕ) f
  have hgap := splitSymplecticAbsoluteSites_two_step_spacing μ hμ e hb
  have hm : (Finset.univ : Finset (Fin (n + 1))).val.map b = sites := by
    dsimp only [b]
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  have he : (fun i ↦ splitSymplecticContent sites (b i)) = splitSymplecticSiteProjection b := by
    funext i
    rw [splitSymplecticSiteProjection_eq_content b hb hgap i, hm]
  have hproj := splitSymplecticSiteProjection_spec b hb hgap
  rw [← he] at hproj
  exact ⟨e, hb, hproj⟩

/-- The truncated content is nondecreasing in the absolute sites of the
dominant weight. Consequently a strict cut in content is a strict cut in
absolute sites. -/
theorem splitSymplecticContent_monotone_on_sites {n : ℕ}
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) :
    let y := fun i : Fin (n + 1) ↦ μ i + (n : ℤ) - 2 * i.val
    let sites := (Finset.univ : Finset (Fin (n + 1))).val.map (fun i ↦ (y i).natAbs)
    MonotoneOn (splitSymplecticContent sites) {b | b ∈ sites} := by
  intro y sites
  obtain ⟨e, hb, hp, _, _⟩ := splitSymplecticContent_projection μ hμ
  intro x hx z hz hxz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (show x ∈ sites from hx)
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp (show z ∈ sites from hz)
  by_cases h : e.symm j ≤ e.symm i
  · simpa only [Equiv.apply_symm_apply] using hp h
  · have he : (y j).natAbs ≤ (y i).natAbs := by
      simpa only [Equiv.apply_symm_apply] using hb (lt_of_not_ge h).le
    rw [le_antisymm hxz he]
end ClassicalFPP
