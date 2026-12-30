import ClassicalFPP.ClassicalRootTable

namespace ClassicalFPP

/-- An absolute spectral gap of width greater than one in a set of coordinate magnitudes. -/
structure AbsoluteSpectralGap (s : Set ℝ) (lo hi : ℝ) : Prop where
  nonneg : 0 ≤ lo
  width : lo + 1 < hi
  upper_mem : hi ∈ s
  separates : ∀ x ∈ s, x ≤ lo ∨ hi ≤ x

open ClassicalCoordinates
open LieAlgebra

/-- A dominant type C parameter outside the FPP has an absolute spectral gap
in the ordered coordinates of its simple-coroot table, including a possible gap above zero. -/
theorem PositiveCartan.DominantRealParameter.exists_typeC_absoluteSpectralGap
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    {C : PositiveCartan g} (Λ : C.DominantRealParameter) {r : ℕ}
    (ht : TauCeti.HasCartanType C.rootSystem C.rootBase (.C (r + 1))) (hout : Λ.OutsideFPP) :
    ∃ (e : Fin (r + 1) ≃ C.rootBase.support) (a : Fin (r + 1) → ℝ) (lo hi : ℝ),
      (∀ i, Λ.pairCoroot (e i).val = adjacentBC 1 a i) ∧
      Antitone a ∧ (∀ i, 0 ≤ a i) ∧ AbsoluteSpectralGap (Set.range a) lo hi := by
  obtain ⟨e, a, ha, hn, he, hiff⟩ := Λ.exists_typeC_table_coordinates ht
  refine ⟨e, a, ?_⟩
  rcases hiff.mp hout with ⟨i, h⟩ | h
  · refine ⟨a i.succ, a i.castSucc, he, ha, hn, hn _, ?_, ⟨_, rfl⟩, ?_⟩
    · simpa [adjacentA, lt_sub_iff_add_lt, add_comm] using h
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j ≤ i.castSucc
      · exact Or.inr (ha hj)
      · exact Or.inl (ha (Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hj)))
  · exact ⟨0, a (Fin.last r), he, ha, hn, le_rfl, by simpa using h, ⟨_, rfl⟩,
      fun _ ⟨j, h⟩ ↦ h ▸ Or.inr (ha (Fin.le_last j))⟩

namespace AbsoluteSpectralGap

variable {s : Set ℝ} {lo hi x : ℝ} (gap : AbsoluteSpectralGap s lo hi)
include gap

/-- If one absolute coordinate of a discrete plane of degree two is in the
low interval, then the other is there as well. The maximum of the two
absolute coordinates is the absolute value of the plane exponent plus one half. -/
theorem real_degree_two_plane {t : ℝ}
    (hplus : |t + 1 / 2| ∈ s) (hminus : |t - 1 / 2| ∈ s)
    (hlow : |t + 1 / 2| ≤ lo ∨ |t - 1 / 2| ≤ lo) : |t| + 1 / 2 ≤ lo := by
  have hdist : |t + 1 / 2| - |t - 1 / 2| ≤ 1 := by
    calc
      _ ≤ |(t + 1 / 2) - (t - 1 / 2)| := abs_sub_abs_le_abs_sub _ _
      _ = 1 := by rw [show (t + 1 / 2) - (t - 1 / 2) = 1 by ring, abs_one]
  have hrev : |t - 1 / 2| - |t + 1 / 2| ≤ 1 := by
    calc
      _ ≤ |(t - 1 / 2) - (t + 1 / 2)| := abs_sub_abs_le_abs_sub _ _
      _ = 1 := by rw [show (t - 1 / 2) - (t + 1 / 2) = -1 by ring, abs_neg, abs_one]
  have hlo : |t + 1 / 2| ≤ lo ∧ |t - 1 / 2| ≤ lo := by
    rcases hlow with h | h
    · exact ⟨h, (gap.separates _ hminus).resolve_right (by linarith [gap.width])⟩
    · exact ⟨(gap.separates _ hplus).resolve_right (by linarith [gap.width]), h⟩
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ t + 1 / 2)] using hlo.1
  · rw [abs_of_nonpos ht]
    linarith [neg_le_abs (t - 1 / 2), hlo.2]

/-- A moving quaternionic line of compact weight zero clears the spherical end threshold. -/
theorem quaternionic_weight_zero (high : hi ≤ x + 1 / 2) (other : |x - 1 / 2| ∈ s) :
    lo + 3 / 2 < x := by
  have hx : 0 ≤ x - 1 / 2 := by linarith [gap.nonneg, gap.width]
  rw [abs_of_nonneg hx] at other
  rcases gap.separates _ other with h | h <;> linarith [gap.width]

/-- A moving quaternionic line of compact weight one clears both endpoint bounds. -/
theorem quaternionic_weight_one (high : hi ≤ x + 1) (other : |x - 1| ∈ s) :
    max lo (1 / 2) < x := by
  refine max_lt (by linarith [gap.width]) ?_
  by_contra! hx
  rw [abs_of_nonpos (show x - 1 ≤ 0 by linarith)] at other
  rcases gap.separates _ other with h | h <;> linarith [gap.width, gap.nonneg]

end AbsoluteSpectralGap

/-- A bound on the absolute fixed exponent excludes both exchange walls throughout the motion. -/
theorem quaternionic_exchange_bounds {lo x y γ c v : ℝ} (hfixed : |y| + γ ≤ lo)
    (hmoving : lo + c < x) (hv : 0 ≤ v) :
    c + γ < min (x + v - y) (x + v + y) := by
  exact lt_min (by linarith [le_abs_self y]) (by linarith [neg_le_abs y])

/-- The magnitude of a split symplectic content in (4.1), with repeated sites counted. -/
noncomputable def splitSymplecticContent (sites : Multiset ℕ) (b : ℕ) : ℝ :=
  max 0 (b - 1 - ((sites.filter (· < b)).card : ℝ) - ((sites.count b - 1 : ℕ) : ℝ) / 2)

/-- At a junction with sites `b` and `-e`, the compact weight difference is
`b + e - 2`. The content estimate includes ties and a zero lower site. -/
theorem splitSymplecticContent_junction (sites : Multiset ℕ) {b e : ℕ} (hb : 1 ≤ b) :
    splitSymplecticContent sites b + splitSymplecticContent sites e ≤ (b : ℝ) + e - 1 := by
  have bound (t : ℕ) {u : ℝ} (hu : 0 ≤ u) (ht : (t : ℝ) - 1 ≤ u) :
      splitSymplecticContent sites t ≤ u := by
    apply max_le hu
    exact (sub_le_self _ (by positivity)).trans ((sub_le_self _ (by positivity)).trans ht)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  linarith [bound b (sub_nonneg.mpr hb') le_rfl, bound e (Nat.cast_nonneg e) (by linarith)]


/-- The decrease of the truncated content within a row is bounded by the
decrease of the absolute site minus one. -/
theorem splitSymplecticContent_row_gap (sites : Multiset ℕ) {b e : ℕ}
    (he : e ∈ sites) (h : e < b) :
    splitSymplecticContent sites b - splitSymplecticContent sites e ≤ (b : ℝ) - e - 1 := by
  have hcount : (sites.filter (· < e)).card + sites.count e ≤ (sites.filter (· < b)).card := by
    rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add]
    apply Multiset.card_le_card
    have hn : sites.filter (fun x ↦ x < e ∧ e = x) = 0 :=
      Multiset.filter_eq_nil.mpr fun _ _ hx ↦ hx.1.ne hx.2.symm
    rw [Multiset.filter_add_filter, hn, add_zero]
    exact Multiset.monotone_filter_right sites fun x hx ↦ hx.elim (fun hxe ↦ hxe.trans h) (· ▸ h)
  have hcount' : ((sites.filter (· < e)).card : ℝ) + sites.count e ≤
      ((sites.filter (· < b)).card : ℝ) := by exact_mod_cast hcount
  have hm : 1 ≤ sites.count e := Multiset.count_pos.mpr he
  have hm' : (1 : ℝ) ≤ (sites.count e : ℝ) := by exact_mod_cast hm
  have hd : (e : ℝ) + 1 ≤ b := by exact_mod_cast h
  unfold splitSymplecticContent
  apply sub_le_iff_le_add.mpr
  apply max_le
  · linarith [le_max_left (0 : ℝ)
      ((e : ℝ) - 1 - ((sites.filter (· < e)).card : ℝ) - ((sites.count e - 1 : ℕ) : ℝ) / 2)]
  · refine le_trans ?_ (add_le_add_right (le_max_right _ _) _)
    rw [Nat.cast_sub hm]
    linarith [Nat.cast_nonneg (α := ℝ) (sites.count b - 1)]

/-- The junction table in the split symplectic transfer lemma, with the two
signed sites written as a positive site and the negative of a nonnegative site. -/
theorem splitSymplecticContent_junction_small (sites : Multiset ℕ) {b e : ℕ}
    (hb : 1 ≤ b) (he : e ∈ sites) :
    (b + e = 2 → splitSymplecticContent sites b = 0 ∧ splitSymplecticContent sites e = 0) ∧
    (b + e = 3 → splitSymplecticContent sites b * splitSymplecticContent sites e = 0) := by
  have hz (d : ℕ) (hd : d ≤ 1) : splitSymplecticContent sites d = 0 := by
    have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    apply max_eq_left
    linarith [Nat.cast_nonneg (α := ℝ) (sites.filter (· < d)).card, Nat.cast_nonneg (α := ℝ) (sites.count d - 1)]
  constructor
  · intro h
    rcases (show (b = 1 ∧ e = 1) ∨ (b = 2 ∧ e = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hz 1 le_rfl, hz 1 le_rfl⟩
    · refine ⟨max_eq_left ?_, hz 0 (by decide)⟩
      have hc : 1 ≤ (sites.filter (· < 2)).card := Multiset.card_pos_iff_exists_mem.mpr
        ⟨0, Multiset.mem_filter.mpr ⟨he, by decide⟩⟩
      have hc' : (1 : ℝ) ≤ ((sites.filter (· < 2)).card : ℝ) := by exact_mod_cast hc
      change (2 : ℝ) - 1 - ((sites.filter (· < 2)).card : ℝ) - ((sites.count 2 - 1 : ℕ) : ℝ) / 2 ≤ 0
      exact (sub_le_self _ (by positivity)).trans (by linarith only [hc'])
  · intro h
    rcases (show b ≤ 1 ∨ e ≤ 1 by omega) with h | h
    · rw [hz b h, zero_mul]
    · rw [hz e h, mul_zero]

/-- Merging two rows of absolute sites with spacing at least two gives
spacing at least two between sites separated by at least two positions. -/
theorem splitSymplecticSites_two_step_spacing {n : ℕ} (b : Fin n → ℕ)
    (hb : Antitone b) (row : Fin n → Bool)
    (hrow : ∀ i j, i < j → row i = row j → b j + 2 ≤ b i)
    (i j : Fin n) (hij : i.val + 2 ≤ j.val) : b j + 2 ≤ b i := by
  let k : Fin n := ⟨i.val + 1, by have := j.isLt; omega⟩
  have hik : i < k := Nat.lt_succ_self _
  have hkj : k < j := by change i.val + 1 < j.val; omega
  by_cases h₁ : row i = row k
  · exact (Nat.add_le_add_right (hb hkj.le) 2).trans (hrow i k hik h₁)
  by_cases h₂ : row i = row j
  · exact hrow i j (hik.trans hkj) h₂
  have h₃ : row k = row j := by
    cases hi : row i <;> cases hk : row k <;> cases hj : row j <;> simp_all
  exact (hrow k j hkj h₃).trans (hb hik.le)

/-- A central site of content at most one half is bounded by the number of
central sites, provided all exterior sites are larger. -/
theorem splitSymplecticCentralSite_le_card
    (central exterior : Multiset ℕ) {b : ℕ} (hb : b ∈ central)
    (hsep : ∀ d ∈ exterior, b < d)
    (hc : splitSymplecticContent (central + exterior) b ≤ 1 / 2) : b ≤ central.card := by
  have hfilter : exterior.filter (· < b) = 0 :=
    Multiset.filter_eq_nil.mpr fun d hd ↦ (hsep d hd).asymm
  have hcount : exterior.count b = 0 :=
    Multiset.count_eq_zero.mpr fun h ↦ (lt_irrefl _) (hsep b h)
  have hcard : (central.filter (· < b)).card + central.count b ≤ central.card := by
    have hz : central.filter (fun d ↦ d < b ∧ b = d) = 0 :=
      Multiset.filter_eq_nil.mpr fun _ _ h ↦ h.1.ne h.2.symm
    rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add, Multiset.filter_add_filter, hz, add_zero]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  have hg := (le_max_right (0 : ℝ) _).trans hc
  have hm : 1 ≤ central.count b := Multiset.count_pos.mpr hb
  simp only [Multiset.filter_add, hfilter, Multiset.count_add, hcount, add_zero, Nat.cast_sub hm] at hg
  have hcard' : ((central.filter (· < b)).card : ℝ) + central.count b ≤ central.card := by exact_mod_cast hcard
  have hm' : (1 : ℝ) ≤ central.count b := by exact_mod_cast hm
  by_contra hn
  have hn' : (central.card : ℝ) + 1 ≤ b := by exact_mod_cast (Nat.lt_of_not_ge hn)
  linarith

/-- A site above the entire central interval has zero content if its absolute
value is at most the size of that interval plus one. -/
theorem splitSymplecticExteriorSite_content_eq_zero
    (central exterior : Multiset ℕ) {b : ℕ} (hsep : ∀ d ∈ central, d < b)
    (hb : b ≤ central.card + 1) : splitSymplecticContent (central + exterior) b = 0 := by
  have hcard : central.card ≤ ((central + exterior).filter (· < b)).card := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hsep, Multiset.card_add]
    exact Nat.le_add_right _ _
  have hcard' : (central.card : ℝ) ≤ (((central + exterior).filter (· < b)).card : ℝ) := by
    exact_mod_cast hcard
  have hb' : (b : ℝ) ≤ (central.card : ℝ) + 1 := by exact_mod_cast hb
  apply max_eq_left
  exact (sub_le_self _ (by positivity)).trans (by linarith only [hcard', hb'])

/-- The central shifted dominant weight in the split symplectic normal form
has every entry between (-1) and (1). -/
theorem splitSymplecticCentralWeight_bounds {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (central exterior : Multiset ℕ) (hcard : central.card = n + 1)
    (hy : ∀ i : Fin (n + 1), (μ i + (n : ℤ) - 2 * i.val).natAbs ∈ central)
    (hsep : ∀ (i : Fin (n + 1)) d, d ∈ exterior → (μ i + (n : ℤ) - 2 * i.val).natAbs < d)
    (hc : ∀ i : Fin (n + 1),
      splitSymplecticContent (central + exterior) (μ i + (n : ℤ) - 2 * i.val).natAbs ≤ 1 / 2) :
    ∀ i, -1 ≤ μ i ∧ μ i ≤ 1 := by
  have hs (i : Fin (n + 1)) : |μ i + (n : ℤ) - 2 * i.val| ≤ (n : ℤ) + 1 := by
    have h := splitSymplecticCentralSite_le_card central exterior (hy i) (hsep i) (hc i)
    rw [hcard] at h
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hu : μ 0 ≤ 1 := by
    have h := (abs_le.mp (hs 0)).2
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at h
    omega
  have hl : -1 ≤ μ (Fin.last n) := by
    have h := (abs_le.mp (hs (Fin.last n))).1
    simp only [Fin.val_last] at h
    omega
  exact fun i ↦ ⟨hl.trans (hμ (Fin.le_last i)), (hμ (Fin.zero_le i)).trans hu⟩
end ClassicalFPP
