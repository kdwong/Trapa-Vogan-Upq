import ClassicalFPP.SectionSixOriginalContents

/-! Separation of the complete retained orthogonal content blocks. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def retainedSites {p q : ℕ} (α : Weight p) (β : Weight q) (ε δ : ℕ) : Multiset ℕ :=
  (sites α β ε δ).filter (· < 2 * zeroLength α + ε)

def exteriorSites {p q : ℕ} (α : Weight p) (β : Weight q) (ε δ : ℕ) : Multiset ℕ :=
  (sites α β ε δ).filter (fun B ↦ ¬ B < 2 * zeroLength α + ε)

theorem retained_add_exterior {p q ε δ : ℕ} (α : Weight p) (β : Weight q) :
    retainedSites α β ε δ + exteriorSites α β ε δ = sites α β ε δ :=
  Multiset.filter_add_not _ _

theorem content_monotone_on_sites {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (κ : ℝ) :
    MonotoneOn (content (sites α β ε δ) κ) {B | B ∈ sites α β ε δ} := by
  intro B hB C hC hBC
  change B ∈ sites α β ε δ at hB
  change C ∈ sites α β ε δ at hC
  cases hn : p + q with
  | zero =>
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p; subst q
    simp [sites, rowSites] at hB
  | succ n =>
    let e₀ : Fin (n + 1) ≃ Fin p ⊕ Fin q := (finCongr hn.symm).trans finSumFinEquiv.symm
    let f := fun i ↦ Sum.elim (site α ε) (site β δ) (e₀ i)
    let e := (Tuple.sort (α := OrderDual ℕ) f).trans e₀
    have hb : Antitone (fun i ↦ Sum.elim (site α ε) (site β δ) (e i)) :=
      Tuple.monotone_sort (α := OrderDual ℕ) f
    have hc := (content_projection hα hβ κ e hb).1
    rw [← enumeration_sites α β ε δ e] at hB hC
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hB
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hC
    by_cases hij : j ≤ i
    · exact hc hij
    · have he := hb (lt_of_not_ge hij).le
      rw [le_antisymm hBC he]

theorem rawContent_add_of_above (R E : Multiset ℕ) (κ : ℝ) (B : ℕ)
    (hE : ∀ x ∈ E, B < x) : rawContent (R + E) κ B = rawContent R κ B := by
  have hf : E.filter (· < B) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ (hE x hx).asymm
  have hc : E.count B = 0 := Multiset.count_eq_zero.mpr fun hx ↦ (lt_irrefl _) (hE B hx)
  simp only [rawContent, Multiset.filter_add, Multiset.count_add, hf, hc, add_zero]

theorem retainedSites_eq_residual {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε) :
    let u := zeroLength α
    let s := retainedRank β u ε δ
    let hs := (retainedRank_bounds hβ hdim).2.2
    retainedSites α β ε δ = rowSites (0 : Weight u) ε + rowSites (tailWeight β hs) δ := by
  intro u s hs
  have he : (prefixSites α ε u + prefixSites β δ s).filter (· < 2 * u + ε) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro B hB
    rcases Multiset.mem_add.mp hB with hB | hB
    · have := prefix_zero_tail_lower hα hB; omega
    · have := prefix_retained_lower hβ hB; omega
  have hr : ∀ B ∈ rowSites (0 : Weight u) ε + rowSites (tailWeight β hs) δ,
      B < 2 * u + ε := by
    intro B hB
    rcases Multiset.mem_add.mp hB with hB | hB
    · rw [zero_rowSites] at hB
      exact zeroSites_lower hB
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hB
      rw [tailWeight_site]
      apply (retained_iff_tail hβ _).mpr
      change q - s ≤ q - s + i.val
      omega
  unfold retainedSites
  rw [original_residual_sites hα hβ hdim, Multiset.filter_add, he,
    Multiset.filter_eq_self.mpr hr, zero_add]

theorem retainedSites_card {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε) :
    (retainedSites α β ε δ).card = zeroLength α + retainedRank β (zeroLength α) ε δ := by
  rw [retainedSites_eq_residual hα hβ hdim]
  simp [rowSites]

/-- Every retained content is at most `d/2`, directly on the original
compact rows. The comparison is with the next site in the complete zero string. -/
theorem retained_content_bound {p q ε δ B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hB : B ∈ retainedSites α β ε δ) :
    content (sites α β ε δ) (((ε : ℝ) + δ) / 2) B ≤
      ((2 * zeroLength α + ε - (2 * retainedRank β (zeroLength α) ε δ + δ) : ℕ) : ℝ) / 2 := by
  let u := zeroLength α
  let s := retainedRank β u ε δ
  let hs := (retainedRank_bounds hβ hdim).2.2
  let κ : ℝ := ((ε : ℝ) + δ) / 2
  let R := retainedSites α β ε δ
  let E := exteriorSites α β ε δ
  let C := 2 * u + ε
  have hBC : B < C := (Multiset.mem_filter.mp hB).2
  have hR : R = rowSites (0 : Weight u) ε + rowSites (tailWeight β hs) δ :=
    retainedSites_eq_residual hα hβ hdim
  have hS : sites (0 : Weight (u + 1)) (tailWeight β hs) ε δ = C ::ₘ R := by
    simp only [sites, zero_rowSites, zeroSites_succ]
    rw [hR, zero_rowSites]
    rfl
  have hraw : rawContent (sites α β ε δ) κ B = rawContent (C ::ₘ R) κ B := by
    have hf : (C ::ₘ R).filter (· < B) = R.filter (· < B) :=
      Multiset.filter_cons_of_neg _ (by omega)
    rw [← retained_add_exterior α β]
    change rawContent (R + E) κ B = _
    rw [rawContent_add_of_above R E κ B (fun x hx ↦ by
      have := (Multiset.mem_filter.mp hx).2
      change ¬ x < C at this
      omega)]
    simp only [rawContent, hf,
      Multiset.count_cons_of_ne (by omega : B ≠ C)]
  have hRC : R.filter (· < C) = R := Multiset.filter_eq_self.mpr fun x hx ↦
    (Multiset.mem_filter.mp hx).2
  have hcount : R.count C = 0 := Multiset.count_eq_zero.mpr fun hx ↦
    (lt_irrefl _) ((Multiset.mem_filter.mp hx).2)
  have hrank := (retainedRank_bounds hβ hdim).2.1
  have hκ : rawContent (C ::ₘ R) κ C =
      ((2 * u + ε - (2 * s + δ) : ℕ) : ℝ) / 2 := by
    have hf : (C ::ₘ R).filter (· < C) = R.filter (· < C) :=
      Multiset.filter_cons_of_neg _ (lt_irrefl C)
    have hcard : R.card = u + s := retainedSites_card hα hβ hdim
    rw [rawContent, hf, hRC, Multiset.count_cons_self, hcount, hcard]
    norm_num only [Nat.zero_add, Nat.sub_self, Nat.cast_zero, zero_div, sub_zero]
    dsimp [C, κ]
    rw [Nat.cast_sub hrank]
    push_cast
    dsimp [s, u]
    ring
  have hmono := content_monotone_on_sites (α := (0 : Weight (u + 1)))
    (β := tailWeight β hs) (ε := ε) (δ := δ)
    (fun _ _ _ ↦ le_rfl) (SectionFive.tailWeight_antitone hβ hs) κ
  have hmB : B ∈ sites (0 : Weight (u + 1)) (tailWeight β hs) ε δ := by
    rw [hS]
    exact Multiset.mem_cons_of_mem hB
  have hmC : C ∈ sites (0 : Weight (u + 1)) (tailWeight β hs) ε δ := by
    rw [hS]
    exact Multiset.mem_cons_self C R
  have hle := hmono hmB hmC hBC.le
  change content (sites (0 : Weight (u + 1)) (tailWeight β hs) ε δ) κ B ≤
    content (sites (0 : Weight (u + 1)) (tailWeight β hs) ε δ) κ C at hle
  unfold content at hle ⊢
  rw [hS, hκ] at hle
  have hnonneg : 0 ≤ ((2 * u + ε - (2 * s + δ) : ℕ) : ℝ) / 2 := by positivity
  rw [max_eq_right hnonneg] at hle
  rw [hraw]
  exact hle

/-- The first exterior raw content, expressed in terms of the actual
residual rank and the multiplicity of its exterior site. -/
theorem first_exterior_rawContent {p q ε δ B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hB : B ∈ exteriorSites α β ε δ)
    (hmin : ∀ x ∈ exteriorSites α β ε δ, B ≤ x) :
    rawContent (sites α β ε δ) (((ε : ℝ) + δ) / 2) B =
      ((2 * zeroLength α + ε - (2 * retainedRank β (zeroLength α) ε δ + δ) : ℕ) : ℝ) / 2 +
        ((B : ℝ) - (2 * zeroLength α + ε)) -
          ((exteriorSites α β ε δ).count B - 1 : ℕ) / 2 := by
  let R := retainedSites α β ε δ
  let E := exteriorSites α β ε δ
  have hcut : 2 * zeroLength α + ε ≤ B := by
    have := (Multiset.mem_filter.mp hB).2
    omega
  have hr : R.filter (· < B) = R := Multiset.filter_eq_self.mpr fun x hx ↦ by
    have := (Multiset.mem_filter.mp hx).2
    omega
  have he : E.filter (· < B) = 0 := Multiset.filter_eq_nil.mpr fun x hx ↦
    not_lt.mpr (hmin x hx)
  have hc : R.count B = 0 := Multiset.count_eq_zero.mpr fun hx ↦ by
    have := (Multiset.mem_filter.mp hx).2
    omega
  have hcard : R.card = zeroLength α + retainedRank β (zeroLength α) ε δ :=
    retainedSites_card hα hβ hdim
  have hdim' := (retainedRank_bounds hβ hdim).2.1
  rw [← retained_add_exterior α β]
  change rawContent (R + E) _ B = _
  rw [rawContent, Multiset.filter_add, hr, he, add_zero, Multiset.count_add, hc,
    zero_add, hcard, Nat.cast_sub hdim']
  push_cast
  ring

theorem exterior_count_le_two {p q ε δ B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) : (exteriorSites α β ε δ).count B ≤ 2 :=
  (Multiset.count_le_of_le B (Multiset.filter_le _ _)).trans (count_le_two hα hβ B)

/-- An exterior site at the cutoff occurs only in the second row and is
single. In that case no retained site is one below the cutoff. -/
theorem exterior_at_cut_sites {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hC : 2 * zeroLength α + ε ∈ exteriorSites α β ε δ) :
    (sites α β ε δ).count (2 * zeroLength α + ε) = 1 ∧
      0 < 2 * zeroLength α + ε - (2 * retainedRank β (zeroLength α) ε δ + δ) ∧
      ∀ B ∈ retainedSites α β ε δ, B + 2 ≤ 2 * zeroLength α + ε := by
  let u := zeroLength α
  let s := retainedRank β u ε δ
  let C := 2 * u + ε
  have hnotA : C ∉ rowSites α ε := by
    rw [rowSites_split α (SectionFive.zeroLength_le α)]
    have hz : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
    rw [hz, zero_rowSites]
    intro h
    rcases Multiset.mem_add.mp h with h | h
    · have := prefix_zero_tail_lower hα h; change C + 1 ≤ C at this; omega
    · have := zeroSites_lower h; change C < C at this; omega
  have hCB : C ∈ rowSites β δ :=
    (Multiset.mem_add.mp (Multiset.mem_filter.mp hC).1).resolve_left hnotA
  have hcB : (rowSites β δ).count C = 1 := by
    have := Multiset.one_le_count_iff_mem.mpr hCB
    have := row_count_le_one (ε := δ) hβ C
    omega
  have hcnt : (sites α β ε δ).count C = 1 := by
    simp only [sites, Multiset.count_add, Multiset.count_eq_zero.mpr hnotA, zero_add, hcB]
  have hbs : zeroLength β ≤ s := (retainedRank_bounds hβ hdim).1
  have hd : 0 < C - (2 * s + δ) := by
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hCB
    have hidx := retained_iff_tail (u := u) (ε := ε) (δ := δ) hβ j
    have hjlt : j.val < q - s := by
      change site β δ j < C ↔ q - s ≤ j.val at hidx
      omega
    have hv := SectionFive.zero_iff_tail hβ j
    change β j = 0 ↔ q - zeroLength β ≤ j.val at hv
    have hp : 1 ≤ β j := by omega
    have := j.isLt
    dsimp [site] at hj
    omega
  refine ⟨hcnt, hd, ?_⟩
  intro B hB
  have hBC : B < C := (Multiset.mem_filter.mp hB).2
  have hmem := (Multiset.mem_filter.mp hB).1
  rcases Multiset.mem_add.mp hmem with ha | hb
  · rw [rowSites_split α (SectionFive.zeroLength_le α)] at ha
    have hz : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
    rw [hz, zero_rowSites] at ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · have := prefix_zero_tail_lower hα ha; change C + 1 ≤ B at this; omega
    · obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp ha
      have hi := Multiset.mem_range.mp hi
      change i < u at hi
      omega
  · have hn := row_sites_not_consecutive hβ hb
    by_contra h
    have he : B + 1 = C := by omega
    exact hn (he ▸ hCB)

theorem first_row_below_cut {p ε B : ℕ} {α : Weight p} (hα : Antitone α)
    (hB : B ∈ rowSites α ε) (hcut : B < 2 * zeroLength α + ε) :
    B + 2 ≤ 2 * zeroLength α + ε := by
  rw [rowSites_split α (SectionFive.zeroLength_le α)] at hB
  have hz : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
  rw [hz, zero_rowSites] at hB
  rcases Multiset.mem_add.mp hB with hB | hB
  · have := prefix_zero_tail_lower hα hB; omega
  · obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp hB
    have hi := Multiset.mem_range.mp hi
    omega

/-- With no intervening site, the raw content difference is the site
difference minus half the total endpoint multiplicity. -/
theorem rawContent_consecutive_gap (S : Multiset ℕ) (κ : ℝ) {T B : ℕ}
    (hT : T ∈ S) (hB : B ∈ S) (hTB : T < B)
    (hgap : ∀ x ∈ S, x < B → x ≤ T) :
    rawContent S κ B - rawContent S κ T =
      (B : ℝ) - T - ((S.count B : ℝ) + S.count T) / 2 := by
  have hf : S.filter (· < T) + S.filter (fun x ↦ T = x) = S.filter (· < B) := by
    have hn : S.filter (fun x ↦ x < T ∧ T = x) = 0 :=
      Multiset.filter_eq_nil.mpr fun _ _ hx ↦ by omega
    rw [Multiset.filter_add_filter, hn, add_zero]
    apply Multiset.filter_congr
    intro x hx
    have := hgap x hx
    omega
  have hc : (S.filter (· < T)).card + S.count T = (S.filter (· < B)).card := by
    rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add, hf]
  have hc' : ((S.filter (· < T)).card : ℝ) + S.count T = (S.filter (· < B)).card := by
    exact_mod_cast hc
  have hmT : 1 ≤ S.count T := Multiset.count_pos.mpr hT
  have hmB : 1 ≤ S.count B := Multiset.count_pos.mpr hB
  dsimp [rawContent]
  rw [Nat.cast_sub hmB, Nat.cast_sub hmT]
  push_cast
  linarith

theorem first_exterior_positive {p q ε δ B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hB : B ∈ exteriorSites α β ε δ)
    (hmin : ∀ x ∈ exteriorSites α β ε δ, B ≤ x) :
    0 < rawContent (sites α β ε δ) (((ε : ℝ) + δ) / 2) B := by
  have hr := first_exterior_rawContent hα hβ hdim hB hmin
  have hC : 2 * zeroLength α + ε ≤ B := by
    have := (Multiset.mem_filter.mp hB).2; omega
  by_cases he : B = 2 * zeroLength α + ε
  · have hnear := exterior_at_cut_sites hα hβ hdim (he ▸ hB)
    have hc : (exteriorSites α β ε δ).count B = 1 := by
      rw [exteriorSites, Multiset.count_filter_of_pos
        (p := fun x : ℕ ↦ ¬ x < 2 * zeroLength α + ε) (Multiset.mem_filter.mp hB).2, he]
      exact hnear.1
    have hd : (0 : ℝ) < (2 * zeroLength α + ε -
        (2 * retainedRank β (zeroLength α) ε δ + δ) : ℕ) := by exact_mod_cast hnear.2.1
    rw [hc] at hr
    norm_num only [Nat.sub_self, Nat.cast_zero, zero_div, sub_zero] at hr
    rw [he] at hr
    push_cast at hr
    rw [he]
    linarith
  · have hb : (2 * zeroLength α + ε : ℕ) + 1 ≤ B := by omega
    have hb' : (2 : ℝ) * zeroLength α + ε + 1 ≤ B := by exact_mod_cast hb
    have hm : (exteriorSites α β ε δ).count B - 1 ≤ 1 := by
      have := exterior_count_le_two (ε := ε) (δ := δ) (B := B) hα hβ; omega
    have hm' : (((exteriorSites α β ε δ).count B - 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm
    have hd := Nat.cast_nonneg (α := ℝ) (2 * zeroLength α + ε -
      (2 * retainedRank β (zeroLength α) ε δ + δ))
    linarith

/-- All retained contents lie strictly below the first exterior content.
The endpoint multiplicities are included, so this also covers ties. -/
theorem first_exterior_content_gap {p q ε δ X B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hX : X ∈ retainedSites α β ε δ) (hB : B ∈ exteriorSites α β ε δ)
    (hmin : ∀ x ∈ exteriorSites α β ε δ, B ≤ x) :
    content (sites α β ε δ) (((ε : ℝ) + δ) / 2) X <
      content (sites α β ε δ) (((ε : ℝ) + δ) / 2) B := by
  let R := retainedSites α β ε δ
  let C := 2 * zeroLength α + ε
  let T := R.toFinset.max' ⟨X, Multiset.mem_toFinset.mpr hX⟩
  have hT : T ∈ R := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
  have hXT : X ≤ T := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hX)
  have hTC : T < C := (Multiset.mem_filter.mp hT).2
  have hCB : C ≤ B := by have := (Multiset.mem_filter.mp hB).2; omega
  have hmT := (Multiset.mem_filter.mp hT).1
  have hmB := (Multiset.mem_filter.mp hB).1
  have hno (x) (hx : x ∈ sites α β ε δ) (hxb : x < B) : x ≤ T := by
    by_cases hr : x < C
    · exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hx, hr⟩))
    · have he : x ∈ exteriorSites α β ε δ := Multiset.mem_filter.mpr ⟨hx, hr⟩
      have := hmin x he
      omega
  have hraw := rawContent_consecutive_gap (sites α β ε δ) (((ε : ℝ) + δ) / 2)
    hmT hmB (by omega) hno
  have hpos := first_exterior_positive hα hβ hdim hB hmin
  have hcB : ((sites α β ε δ).count B : ℝ) ≤ 2 := by exact_mod_cast count_le_two hα hβ B
  have hcT : ((sites α β ε δ).count T : ℝ) ≤ 2 := by exact_mod_cast count_le_two hα hβ T
  have hstep : (1 / 2 : ℝ) ≤ (B : ℝ) - T -
      (((sites α β ε δ).count B : ℝ) + (sites α β ε δ).count T) / 2 := by
    by_cases he : B = C
    · have hn := exterior_at_cut_sites hα hβ hdim (by simpa only [he] using hB)
      have ht : T + 2 ≤ B := by simpa only [he] using hn.2.2 T hT
      have ht' : (T : ℝ) + 2 ≤ B := by exact_mod_cast ht
      have hcnt : (sites α β ε δ).count B = 1 := by simpa only [he] using hn.1
      rw [hcnt]
      norm_num only [Nat.cast_one]
      linarith
    · have hbig : C + 1 ≤ B := by omega
      by_cases ht : T + 1 = C
      · have hnot : T ∉ rowSites α ε := by
          intro ha
          have := first_row_below_cut hα ha hTC
          omega
        have hcnt : (sites α β ε δ).count T ≤ 1 := by
          simpa only [sites, Multiset.count_add, Multiset.count_eq_zero.mpr hnot, zero_add]
            using row_count_le_one (ε := δ) hβ T
        have hcnt' : ((sites α β ε δ).count T : ℝ) ≤ 1 := by exact_mod_cast hcnt
        have hd : T + 2 ≤ B := by omega
        have hd' : (T : ℝ) + 2 ≤ B := by exact_mod_cast hd
        linarith
      · have hd : T + 3 ≤ B := by omega
        have hd' : (T : ℝ) + 3 ≤ B := by exact_mod_cast hd
        linarith
  have hlast : content (sites α β ε δ) (((ε : ℝ) + δ) / 2) T <
      content (sites α β ε δ) (((ε : ℝ) + δ) / 2) B := by
    unfold content
    rw [max_eq_right hpos.le]
    apply max_lt hpos
    linarith
  exact lt_of_le_of_lt (content_monotone_on_sites hα hβ _
    (Multiset.mem_filter.mp hX).1 hmT hXT) hlast

/-- Every retained content is strictly smaller than every exterior
content. Thus the original cutoff does not divide an equal-content block. -/
theorem retained_exterior_content_gap {p q ε δ X Y : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hX : X ∈ retainedSites α β ε δ) (hY : Y ∈ exteriorSites α β ε δ) :
    content (sites α β ε δ) (((ε : ℝ) + δ) / 2) X <
      content (sites α β ε δ) (((ε : ℝ) + δ) / 2) Y := by
  let E := exteriorSites α β ε δ
  let B := E.toFinset.min' ⟨Y, Multiset.mem_toFinset.mpr hY⟩
  have hB : B ∈ E := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
  have hmin (x) (hx : x ∈ E) : B ≤ x := Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hx)
  exact lt_of_lt_of_le (first_exterior_content_gap hα hβ hdim hX hB hmin)
    (content_monotone_on_sites hα hβ _ (Multiset.mem_filter.mp hB).1
      (Multiset.mem_filter.mp hY).1 (hmin Y hY))

theorem exterior_content_positive {p q ε δ B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hB : B ∈ exteriorSites α β ε δ) :
    0 < content (sites α β ε δ) (((ε : ℝ) + δ) / 2) B := by
  let E := exteriorSites α β ε δ
  let T := E.toFinset.min' ⟨B, Multiset.mem_toFinset.mpr hB⟩
  have hT : T ∈ E := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
  have hmin (x) (hx : x ∈ E) : T ≤ x := Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hx)
  have hpos := first_exterior_positive hα hβ hdim hT hmin
  have hpos' : 0 < content (sites α β ε δ) (((ε : ℝ) + δ) / 2) T :=
    lt_of_lt_of_le hpos (le_max_right _ _)
  exact lt_of_lt_of_le hpos' (content_monotone_on_sites hα hβ _
    (Multiset.mem_filter.mp hT).1 (Multiset.mem_filter.mp hB).1 (hmin B hB))

/-- The retained sites are a union of entire content blocks of the
original compact rows, including the content-zero block. -/
theorem complete_content_blocks {p q ε δ X Y : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hX : X ∈ sites α β ε δ) (hY : Y ∈ sites α β ε δ)
    (hcontent : content (sites α β ε δ) (((ε : ℝ) + δ) / 2) X =
      content (sites α β ε δ) (((ε : ℝ) + δ) / 2) Y) :
    X ∈ retainedSites α β ε δ ↔ Y ∈ retainedSites α β ε δ := by
  constructor
  · intro hXR
    by_contra hYR
    have hn : ¬ Y < 2 * zeroLength α + ε := fun h ↦
      hYR (Multiset.mem_filter.mpr ⟨hY, h⟩)
    have hYE : Y ∈ exteriorSites α β ε δ := Multiset.mem_filter.mpr ⟨hY, hn⟩
    have h := retained_exterior_content_gap hα hβ hdim hXR hYE
    rw [hcontent] at h
    exact lt_irrefl _ h
  · intro hYR
    by_contra hXR
    have hn : ¬ X < 2 * zeroLength α + ε := fun h ↦
      hXR (Multiset.mem_filter.mpr ⟨hX, h⟩)
    have hXE : X ∈ exteriorSites α β ε δ := Multiset.mem_filter.mpr ⟨hX, hn⟩
    have h := retained_exterior_content_gap hα hβ hdim hYR hXE
    rw [hcontent] at h
    exact lt_irrefl _ h

theorem zero_content_retained {p q ε δ B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hB : B ∈ sites α β ε δ)
    (hz : content (sites α β ε δ) (((ε : ℝ) + δ) / 2) B = 0) :
    B ∈ retainedSites α β ε δ := by
  by_contra hn
  have hnot : ¬ B < 2 * zeroLength α + ε := fun h ↦
    hn (Multiset.mem_filter.mpr ⟨hB, h⟩)
  have hE : B ∈ exteriorSites α β ε δ := Multiset.mem_filter.mpr ⟨hB, hnot⟩
  have h := exterior_content_positive hα hβ hdim hE
  rw [hz] at h
  exact lt_irrefl _ h

end ClassicalFPP.SectionSix
