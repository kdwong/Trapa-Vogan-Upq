import ClassicalFPP.SectionSixContents
import ClassicalFPP.SplitSymplecticProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

noncomputable section

open scoped BigOperators

namespace ClassicalFPP.SectionSix

/-- The correction at each adjacent pair of equal absolute sites. -/
private def halfTie {n : ℕ} (b : Fin (n + 1) → ℕ) (i : Fin n) : ℝ :=
  if b i.castSucc = b i.succ then 1 / 2 else 0

/-- The shifted site before imposing the inequalities of the dominant chamber. -/
private def shiftedSite {n : ℕ} (b : Fin (n + 1) → ℕ) (κ : ℝ) (i : Fin (n + 1)) : ℝ :=
  (b i : ℝ) - n - κ + i.val

/-- Averaging adjacent equal-site pairs and truncating at zero. -/
def siteProjection {n : ℕ} (b : Fin (n + 1) → ℕ) (κ : ℝ) (i : Fin (n + 1)) : ℝ :=
  max 0 (shiftedSite b κ i + Fin.snoc (α := fun _ ↦ ℝ) (halfTie b) 0 i -
    Fin.cons (α := fun _ ↦ ℝ) 0 (halfTie b) i)

/-- For antitone integral sites with two-step spacing, the averaged and
truncated vector lies in the dominant chamber and is the Euclidean projection
of the shifted sites onto that chamber. -/
theorem siteProjection_spec {n : ℕ} (b : Fin (n + 1) → ℕ) (κ : ℝ)
    (hb : Antitone b) (hgap : ∀ i j : Fin (n + 1), i.val + 2 ≤ j.val → b j + 2 ≤ b i) :
    let p := siteProjection b κ
    Antitone p ∧ (∀ i, 0 ≤ p i) ∧
      ∀ y : Fin (n + 1) → ℝ, Antitone y → (∀ i, 0 ≤ y i) →
        (∑ i, (p i - ((b i : ℝ) - n - κ + i.val)) ^ 2) + (∑ i, (y i - p i) ^ 2) ≤
          ∑ i, (y i - ((b i : ℝ) - n - κ + i.val)) ^ 2 := by
  let a := shiftedSite b κ
  let t := halfTie b
  let L : Fin (n + 1) → ℝ := Fin.snoc t 0
  let R : Fin (n + 1) → ℝ := Fin.cons 0 t
  let g := fun i ↦ a i + L i - R i
  let p := fun i ↦ max 0 (g i)
  have ha (i : Fin n) : a i.succ = a i.castSucc + 1 + (b i.succ : ℝ) - b i.castSucc := by
    simp only [a, shiftedSite, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
    ring
  have ht (i : Fin n) : 0 ≤ t i ∧ t i ≤ 1 / 2 := by
    dsimp [t, halfTie]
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
theorem siteProjection_eq_content {n : ℕ} (b : Fin (n + 1) → ℕ) (κ : ℝ)
    (hb : Antitone b) (hgap : ∀ i j : Fin (n + 1), i.val + 2 ≤ j.val → b j + 2 ≤ b i)
    (i : Fin (n + 1)) :
    siteProjection b κ i =
      content ((Finset.univ : Finset (Fin (n + 1))).val.map b) κ (b i) := by
  let s : Finset (Fin (n + 1)) := Finset.univ
  let sites := s.val.map b
  let after (j : Fin (n + 1)) := s.filter (fun k ↦ j < k ∧ b j = b k)
  let before (j : Fin (n + 1)) := s.filter (fun k ↦ k < j ∧ b j = b k)
  let lower := s.filter (fun k ↦ b k < b i)
  let t := halfTie b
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
      by_cases he : b k.castSucc = b k.succ <;> norm_num [he, L, t, halfTie]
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
      by_cases he : b k.castSucc = b k.succ <;> norm_num [he, R, t, halfTie]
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
  unfold siteProjection
  change max 0 (shiftedSite b κ i + L i - R i) = content sites κ (b i)
  unfold content rawContent
  congr 1
  rw [hlower, htied]
  dsimp only [shiftedSite]
  linarith only [hlower', haCard i, hbCard i]


theorem exists_ordered_sites {p q : ℕ} (α : Weight p) (β : Weight q) (ε δ : ℕ) :
    ∃ e : Fin (p + q) ≃ Fin p ⊕ Fin q,
      Antitone (fun i ↦ Sum.elim (site α ε) (site β δ) (e i)) := by
  let f : Fin (p + q) → ℕ := fun i ↦ Sum.elim (site α ε) (site β δ) (finSumFinEquiv.symm i)
  exact ⟨(Tuple.sort (α := OrderDual ℕ) f).trans finSumFinEquiv.symm,
    Tuple.monotone_sort (α := OrderDual ℕ) f⟩

theorem enumeration_sites {p q n : ℕ} (α : Weight p) (β : Weight q) (ε δ : ℕ)
    (e : Fin n ≃ Fin p ⊕ Fin q) :
    Finset.univ.val.map (fun i ↦ Sum.elim (site α ε) (site β δ) (e i)) = sites α β ε δ := by
  change Finset.univ.val.map ((Sum.elim (site α ε) (site β δ)) ∘ e) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  change (Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr).map
    (Sum.elim (site α ε) (site β δ)) = _
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

theorem ordered_sites_spacing {p q n : ℕ} {α : Weight p} {β : Weight q} {ε δ : ℕ}
    (hα : Antitone α) (hβ : Antitone β) (e : Fin n ≃ Fin p ⊕ Fin q)
    (hb : Antitone (fun i ↦ Sum.elim (site α ε) (site β δ) (e i))) :
    ∀ i j, i.val + 2 ≤ j.val →
      Sum.elim (site α ε) (site β δ) (e j) + 2 ≤ Sum.elim (site α ε) (site β δ) (e i) := by
  let b := fun i ↦ Sum.elim (site α ε) (site β δ) (e i)
  apply splitSymplecticSites_two_step_spacing b hb (fun i ↦ (e i).isLeft)
  intro i j hij he
  have hne : e i ≠ e j := fun h ↦ hij.ne (e.injective h)
  have hle := hb hij.le
  cases hi : e i with
  | inl u =>
    cases hj : e j with
    | inl v =>
      have huv : u ≠ v := fun h ↦ hne (by simpa [hi, hj, h])
      rcases lt_or_gt_of_ne huv with h | h
      · simpa [b, hi, hj] using site_spacing (ε := ε) hα h
      · have h' := site_spacing (ε := ε) hα h
        simp only [hi, hj, Sum.elim_inl] at hle
        omega
    | inr v => simp [hi, hj] at he
  | inr u =>
    cases hj : e j with
    | inl v => simp [hi, hj] at he
    | inr v =>
      have huv : u ≠ v := fun h ↦ hne (by simpa [hi, hj, h])
      rcases lt_or_gt_of_ne huv with h | h
      · simpa [b, hi, hj] using site_spacing (ε := δ) hβ h
      · have h' := site_spacing (ε := δ) hβ h
        simp only [hi, hj, Sum.elim_inr] at hle
        omega


open scoped BigOperators

/-- The orthogonal content formula is the unique nearest point in the
nonnegative decreasing chamber to the sorted sites minus the relevant `ρ`.
For a common half-integral row shift `t`, take `κ=(ε+δ)/2-t`. -/
theorem content_projection {p q n ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (κ : ℝ)
    (e : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (hb : Antitone (fun i ↦ Sum.elim (site α ε) (site β δ) (e i))) :
    let b := fun i ↦ Sum.elim (site α ε) (site β δ) (e i)
    let c := fun i ↦ content (sites α β ε δ) κ (b i)
    Antitone c ∧ (∀ i, 0 ≤ c i) ∧
      ∀ z : Fin (n + 1) → ℝ, Antitone z → (∀ i, 0 ≤ z i) →
        (∑ i, (c i - ((b i : ℝ) - n - κ + i.val)) ^ 2) + (∑ i, (z i - c i) ^ 2) ≤
          ∑ i, (z i - ((b i : ℝ) - n - κ + i.val)) ^ 2 := by
  intro b c
  have he : siteProjection b κ = c := by
    funext i
    rw [siteProjection_eq_content b κ hb (ordered_sites_spacing hα hβ e hb),
      enumeration_sites α β ε δ e]
  have h := siteProjection_spec b κ hb (ordered_sites_spacing hα hβ e hb)
  rwa [he] at h

theorem projection_unique {n : ℕ} (a p q : Fin n → ℝ)
    (hp : Antitone p) (hp₀ : ∀ i, 0 ≤ p i)
    (hP : ∀ z : Fin n → ℝ, Antitone z → (∀ i, 0 ≤ z i) →
      (∑ i, (p i - a i) ^ 2) + (∑ i, (z i - p i) ^ 2) ≤ ∑ i, (z i - a i) ^ 2)
    (hq : Antitone q) (hq₀ : ∀ i, 0 ≤ q i)
    (hQ : ∀ z : Fin n → ℝ, Antitone z → (∀ i, 0 ≤ z i) →
      (∑ i, (q i - a i) ^ 2) ≤ ∑ i, (z i - a i) ^ 2) : q = p := by
  have h₁ := hP q hq hq₀
  have h₂ := hQ p hp hp₀
  have hz : (∑ i, (q i - p i) ^ 2) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (q i - p i))).mp hz
  exact funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))

/-- Reflection of the final coordinate reduces the type D minimization
to the nonnegative decreasing chamber when the final unaveraged coordinate
is nonnegative. This includes the even--even orthogonal case. -/
theorem typeD_projection {n : ℕ} (a p : Fin (n + 1) → ℝ)
    (ha : 0 ≤ a (Fin.last n))
    (hP : ∀ z : Fin (n + 1) → ℝ, Antitone z → (∀ i, 0 ≤ z i) →
      (∑ i, (p i - a i) ^ 2) ≤ ∑ i, (z i - a i) ^ 2)
    (z : Fin (n + 1) → ℝ)
    (hz : Antitone (fun i : Fin n ↦ z i.castSucc))
    (hend : ∀ i : Fin n, |z (Fin.last n)| ≤ z i.castSucc) :
    (∑ i, (p i - a i) ^ 2) ≤ ∑ i, (z i - a i) ^ 2 := by
  let w : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ z i.castSucc) |z (Fin.last n)|
  have hw : Antitone w := by
    intro i j hij
    by_cases hi : i = Fin.last n
    · have hj : j = Fin.last n := le_antisymm (Fin.le_last j) (hi ▸ hij)
      rw [hi, hj]
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    by_cases hj : j = Fin.last n
    · rw [hj]
      simpa [w] using hend i
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    simpa [w] using hz hij
  have hw₀ : ∀ i, 0 ≤ w i := by
    intro i
    refine Fin.lastCases (by simp [w]) (fun i ↦ ?_) i
    simpa [w] using (abs_nonneg (z (Fin.last n))).trans (hend i)
  have h := hP w hw hw₀
  apply h.trans
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
  apply add_le_add_right
  rcases le_total 0 (z (Fin.last n)) with he | he
  · rw [abs_of_nonneg he]
  · rw [abs_of_nonpos he]
    nlinarith

/-- In odd--odd signature the additional real coordinate has shifted
coordinate zero. Adjoining zero to the compact projection gives the
projection onto the type D chamber, even when a compact tied tail vanishes. -/
theorem typeD_with_zero_projection {n : ℕ} (a p : Fin n → ℝ)
    (hp : Antitone p) (hp₀ : ∀ i, 0 ≤ p i)
    (hP : ∀ z : Fin n → ℝ, Antitone z → (∀ i, 0 ≤ z i) →
      (∑ i, (p i - a i) ^ 2) ≤ ∑ i, (z i - a i) ^ 2) :
    let A := Fin.snoc a 0
    let P := Fin.snoc p 0
    Antitone P ∧ (∀ i, 0 ≤ P i) ∧
      ∀ z : Fin (n + 1) → ℝ, Antitone (fun i : Fin n ↦ z i.castSucc) →
        (∀ i : Fin n, |z (Fin.last n)| ≤ z i.castSucc) →
        (∑ i, (P i - A i) ^ 2) ≤ ∑ i, (z i - A i) ^ 2 := by
  intro A P
  have hanti : Antitone P := by
    intro i j hij
    by_cases hi : i = Fin.last n
    · have hj : j = Fin.last n := le_antisymm (Fin.le_last j) (hi ▸ hij)
      rw [hi, hj]
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    by_cases hj : j = Fin.last n
    · rw [hj]
      simpa [P] using hp₀ i
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    simpa [P] using hp hij
  refine ⟨hanti, ?_, ?_⟩
  · intro i
    exact Fin.lastCases (by simp [P]) (fun i ↦ by simpa [P] using hp₀ i) i
  · intro z hz hend
    have hz₀ (i : Fin n) : 0 ≤ z i.castSucc := (abs_nonneg _).trans (hend i)
    have h := hP (fun i ↦ z i.castSucc) hz hz₀
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [P, A, Fin.snoc_castSucc, Fin.snoc_last, sub_self, zero_pow (by decide : 2 ≠ 0),
      add_zero, sub_zero]
    exact h.trans (le_add_of_nonneg_right (sq_nonneg _))

end ClassicalFPP.SectionSix
