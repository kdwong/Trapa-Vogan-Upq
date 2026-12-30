import ClassicalFPP.SymplecticSpectralGap
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

noncomputable section

namespace ClassicalFPP

private theorem card_filter_mapped_univ {I X : Type*} [Fintype I] (f : I → X)
    (P : X → Prop) [DecidablePred P] :
    ((Finset.univ.val.map f).filter P).card = (Finset.univ.filter fun i ↦ P (f i)).card := by
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

private theorem plateau_counts_at_cut {n₀ p b : ℕ} (central exterior : Multiset ℕ)
    (hc : ∀ x ∈ central, x ≤ n₀ + 1) (hx : ∀ x ∈ exterior, n₀ + 2 * p + 1 < x)
    (hl : n₀ + 1 < b) (hu : b ≤ n₀ + 2 * p + 1) :
    central.filter (· < b) = central ∧ exterior.filter (· < b) = 0 ∧
      central.count b = 0 ∧ exterior.count b = 0 := by
  have h₁ x hx' := (hc x hx').trans_lt hl
  have h₂ x hx' := hu.trans_lt (hx x hx')
  exact ⟨Multiset.filter_eq_self.mpr h₁,
    Multiset.filter_eq_nil.mpr (fun x hx' ↦ (h₂ x hx').asymm),
    Multiset.count_eq_zero.mpr (fun hb ↦ (lt_irrefl b) (h₁ b hb)),
    Multiset.count_eq_zero.mpr (fun hb ↦ (lt_irrefl b) (h₂ b hb))⟩

/-- The two sites retained in each split symplectic plateau pair have the
same content, including the case in which the sites coincide. -/
theorem splitSymplectic_plateau_pair_contents
    {p q n₀ : ℕ} (central exterior : Multiset ℕ)
    (hcard : central.card = n₀) (hcentral : ∀ x ∈ central, x ≤ n₀ + 1)
    (hexterior : ∀ x ∈ exterior, n₀ + 2 * p + 1 < x)
    (r e : Fin q → ℕ) (hr : StrictMono r)
    (hr₀ : ∀ i, 1 ≤ r i) (hrp : ∀ i, r i ≤ p) (he : ∀ i, e i ≤ 1) :
    let P := fun j : Fin p ↦ n₀ + 2 * (j.val + 1)
    let Q := fun i : Fin q ↦ n₀ + 2 * r i + e i
    let sites := central + Finset.univ.val.map P + Finset.univ.val.map Q + exterior
    ∀ (i : Fin q) (d : ℕ), d ≤ e i →
      splitSymplecticContent sites (n₀ + 2 * r i + d) =
        (r i : ℝ) - (i.val + 1) + (1 + e i) / 2 := by
  intro P Q sites i d hd
  let b := n₀ + 2 * r i + d
  have hri := hr₀ i
  have hrep := hrp i
  have hei := he i
  obtain ⟨hcl, hel, hce, hee⟩ := plateau_counts_at_cut (b := b) central exterior hcentral hexterior
    (by dsimp [b]; omega) (by dsimp [b]; omega)
  have hpl : ((Finset.univ.val.map P).filter (· < b)).card = r i - 1 + d := by
    rw [card_filter_mapped_univ]
    have hset : (Finset.univ.filter fun j ↦ P j < b) =
        (Finset.univ.filter fun j : Fin p ↦ j.val < r i - 1 + d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, b]
      omega
    rw [hset, Fin.card_filter_val_lt, min_eq_right]
    omega
  have hql (j : Fin q) : Q j < b ↔ j < i := by
    have hej := he j
    rcases lt_trichotomy j i with h | rfl | h
    · have hv := hr h
      simp only [Q, b]
      exact iff_of_true (by omega) h
    · exact iff_of_false (by dsimp [Q, b]; omega) (lt_irrefl _)
    · have hv := hr h
      exact iff_of_false (by dsimp [Q, b]; omega) h.asymm
  have hqcard : ((Finset.univ.val.map Q).filter (· < b)).card = i.val := by
    rw [card_filter_mapped_univ]
    have hset : (Finset.univ.filter fun j ↦ Q j < b) = Finset.Iio i := by
      ext j
      simp [hql]
    rw [hset, Fin.card_Iio]
  have hz : r i - 1 < p := by omega
  let j₀ : Fin p := ⟨r i - 1, hz⟩
  have hpe : (Finset.univ.val.map P).count b = 1 - d := by
    rw [Multiset.count_eq_card_filter_eq, card_filter_mapped_univ]
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hset : (Finset.univ.filter fun j ↦ n₀ + 2 * r i + 0 = P j) = {j₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, P,
          Fin.ext_iff, j₀]
        omega
      simp only [b, hset, Finset.card_singleton, Nat.sub_zero]
    · have hset : (Finset.univ.filter fun j ↦ n₀ + 2 * r i + 1 = P j) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
        refine iff_false_intro fun h ↦ ?_
        change n₀ + 2 * r i + 1 = n₀ + 2 * (j.val + 1) at h
        have h' : n₀ + (2 * r i + 1) = n₀ + 2 * (j.val + 1) := by simpa only [Nat.add_assoc] using h
        have hmod := congrArg (fun u : ℕ ↦ u % 2) (Nat.add_left_cancel h')
        omega
      simp only [b, hset, Finset.card_empty, Nat.sub_self]
  have hqe (j : Fin q) : b = Q j ↔ j = i ∧ d = e i := by
    have hej := he j
    rcases lt_trichotomy j i with h | rfl | h
    · have hv := hr h
      exact iff_of_false (by dsimp [b, Q]; omega) (fun h' ↦ h.ne h'.1)
    · simp only [true_and, b, Q]
      omega
    · have hv := hr h
      exact iff_of_false (by dsimp [b, Q]; omega) (fun h' ↦ h.ne h'.1.symm)
  have hqeq : (Finset.univ.val.map Q).count b = if d = e i then 1 else 0 := by
    rw [Multiset.count_eq_card_filter_eq, card_filter_mapped_univ]
    by_cases h : d = e i
    · have hset : (Finset.univ.filter fun j ↦ b = Q j) = {i} := by ext j; simp [hqe, h]
      simp [hset, h]
    · have hset : (Finset.univ.filter fun j ↦ b = Q j) = ∅ := by ext j; simp [hqe, h]
      simp [hset, h]
  have hbelow : (sites.filter (· < b)).card = n₀ + (r i - 1 + d) + i.val := by
    simp only [sites, Multiset.filter_add, hcl, hel, add_zero, Multiset.card_add, hcard, hpl, hqcard]
  have hcount : sites.count b = 2 - e i := by
    simp only [sites, Multiset.count_add, hce, hee, hpe, hqeq, zero_add, add_zero]
    split <;> omega
  have hind (j : ℕ) (hj : j < q) : j + 1 ≤ r ⟨j, hj⟩ := by
    induction j with
    | zero => exact hr₀ _
    | succ j ih =>
      have hj' : j < q := by omega
      have h₁ := ih hj'
      have h₂ := hr (show (⟨j, hj'⟩ : Fin q) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
      omega
  have hidx : (i.val : ℝ) + 1 ≤ r i := by exact_mod_cast hind i.val i.isLt
  have hγ : 0 ≤ (r i : ℝ) - (i.val + 1) + (1 + e i) / 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (e i)]
  have hbelow' : ((sites.filter (· < b)).card : ℝ) =
      (n₀ : ℝ) + (r i - 1) + d + i.val := by
    rw [hbelow]
    push_cast [hri]
    ring
  have hcount' : ((sites.count b - 1 : ℕ) : ℝ) = 1 - (e i : ℝ) := by
    rw [hcount, show 2 - e i - 1 = 1 - e i by omega, Nat.cast_sub hei, Nat.cast_one]
  have hb : (b : ℝ) = (n₀ : ℝ) + 2 * (r i : ℝ) + d := by simp [b]
  change splitSymplecticContent sites b = _
  have hf : (b : ℝ) - 1 - ((sites.filter (· < b)).card : ℝ) - ((sites.count b - 1 : ℕ) : ℝ) / 2 =
      (r i : ℝ) - (i.val + 1) + (1 + e i) / 2 := by
    rw [hbelow', hcount', hb]
    ring
  exact (congrArg (max 0) hf).trans (max_eq_right hγ)


/-- An unmatched positive plateau site has content equal to its position
minus the number of paired positions preceding it. -/
theorem splitSymplectic_plateau_unmatched_content
    {p q n₀ : ℕ} (central exterior : Multiset ℕ)
    (hcard : central.card = n₀) (hcentral : ∀ x ∈ central, x ≤ n₀ + 1)
    (hexterior : ∀ x ∈ exterior, n₀ + 2 * p + 1 < x)
    (r e : Fin q → ℕ) (hr : StrictMono r)
    (hr₀ : ∀ i, 1 ≤ r i) (he : ∀ i, e i ≤ 1)
    (u : ℕ) (hu : 1 ≤ u) (hup : u ≤ p) (hun : ∀ i, r i ≠ u) :
    let P := fun j : Fin p ↦ n₀ + 2 * (j.val + 1)
    let Q := fun i : Fin q ↦ n₀ + 2 * r i + e i
    let sites := central + Finset.univ.val.map P + Finset.univ.val.map Q + exterior
    splitSymplecticContent sites (n₀ + 2 * u) =
      (u : ℝ) - ((Finset.univ.filter fun i ↦ r i < u).card : ℝ) := by
  intro P Q sites
  let b := n₀ + 2 * u
  let R := Finset.univ.filter fun i ↦ r i < u
  let j₀ : Fin p := ⟨u - 1, by omega⟩
  obtain ⟨hcl, hel, hce, hee⟩ := plateau_counts_at_cut (b := b) central exterior hcentral hexterior
    (by dsimp [b]; omega) (by dsimp [b]; omega)
  have hpl : ((Finset.univ.val.map P).filter (· < b)).card = u - 1 := by
    rw [card_filter_mapped_univ]
    have hset : (Finset.univ.filter fun j ↦ P j < b) =
        (Finset.univ.filter fun j : Fin p ↦ j.val < u - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, b]
      omega
    rw [hset, Fin.card_filter_val_lt, min_eq_right]
    omega
  have hP : Function.Injective P := fun a c h ↦ Fin.ext (by dsimp [P] at h; omega)
  have hbP : b = P j₀ := by dsimp [b, P, j₀]; omega
  have hpe : (Finset.univ.val.map P).count b = 1 := by
    rw [hbP, Multiset.count_map_eq_count' _ _ hP, Multiset.count_univ]
  have hql : ((Finset.univ.val.map Q).filter (· < b)).card = R.card := by
    rw [card_filter_mapped_univ]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, b, R]
    have := he j
    omega
  have hqe : (Finset.univ.val.map Q).count b = 0 := Multiset.count_eq_zero.mpr fun hb ↦ by
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hb
    have he' := he j
    apply hun j
    dsimp [Q, b] at hj
    omega
  have hbelow : (sites.filter (· < b)).card = n₀ + (u - 1) + R.card := by
    simp only [sites, Multiset.filter_add, hcl, hel, add_zero, Multiset.card_add, hcard, hpl, hql]
  have htied : sites.count b = 1 := by
    simp only [sites, Multiset.count_add, hce, hee, hpe, hqe, zero_add, add_zero]
  have hR : R.card ≤ u - 1 := by
    have hsub : R.image r ⊆ Finset.Ico 1 u := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_Ico.mpr ⟨hr₀ i, (Finset.mem_filter.mp hi).2⟩
    simpa only [Finset.card_image_of_injective _ hr.injective, Nat.card_Ico] using Finset.card_le_card hsub
  have hR' : (R.card : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hR.trans (Nat.sub_le _ _))
  have hb' : (b : ℝ) = (n₀ : ℝ) + 2 * (u : ℝ) := by simp [b]
  have hval : (b : ℝ) - 1 - ((sites.filter (· < b)).card : ℝ) -
      ((sites.count b - 1 : ℕ) : ℝ) / 2 = (u : ℝ) - (R.card : ℝ) := by
    rw [hbelow, htied, hb']
    push_cast [hu]
    ring
  exact (congrArg (max 0) hval).trans (max_eq_right (sub_nonneg.mpr hR'))

/-- In increasing order, the unmatched plateau positions have contents
$1,\ldots,p-\#R$, where (R) is the set of paired positions. -/
theorem splitSymplectic_plateau_unmatched_enumeration
    (p : ℕ) (R : Finset ℕ) (hR : R ⊆ Finset.Icc 1 p) :
    ∃ E : Fin (p - R.card) ≃o ↥(Finset.Icc 1 p \ R),
      ∀ j, (E j).val - (R.filter (· < (E j).val)).card = j.val + 1 := by
  let T := Finset.Icc 1 p \ R
  have hT : T.card = p - R.card := by
    simp only [T, Finset.card_sdiff_of_subset hR, Nat.card_Icc, Nat.add_sub_cancel]
  let E := T.orderIsoOfFin hT
  let f := T.orderEmbOfFin hT
  refine ⟨E, fun j ↦ ?_⟩
  let x := (E j).val
  have hx : x ≤ p := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (E j).property).1).2
  have hmap : (Finset.Iio j).map f.toEmbedding = T.filter (· < x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨(E i).property, E.strictMono (Finset.mem_Iio.mp hi)⟩
    · intro hy
      obtain ⟨hym, hyx⟩ := Finset.mem_filter.mp hy
      let i := E.symm ⟨y, hym⟩
      have he : E i = ⟨y, hym⟩ := E.apply_symm_apply _
      refine Finset.mem_map.mpr ⟨i, Finset.mem_Iio.mpr (E.lt_iff_lt.mp ?_), congrArg Subtype.val he⟩
      rw [he]
      exact hyx
  have hrank : (T.filter (· < x)).card = j.val := by
    rw [← hmap, Finset.card_map, Fin.card_Iio]
  let A := R.filter (· < x)
  let S := Finset.Ico 1 x
  have hA : A ⊆ S := fun i hi ↦
    Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp (hR (Finset.mem_filter.mp hi).1)).1, (Finset.mem_filter.mp hi).2⟩
  have hcut : S \ A = T.filter (· < x) := by
    ext y
    by_cases h : y ∈ R <;> simp [T, S, A, h] <;> omega
  have hsize := Finset.card_sdiff_add_card_eq_card hA
  rw [hcut, hrank] at hsize
  change j.val + A.card = (Finset.Ico 1 x).card at hsize
  rw [Nat.card_Ico] at hsize
  change x - A.card = j.val + 1
  have hx' : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (E j).property).1).1
  omega

private theorem plateau_position_upper {p q : ℕ} (r : Fin q → ℕ)
    (hr : StrictMono r) (hp : ∀ i, r i ≤ p) (i : Fin q) :
    r i + q ≤ p + i.val + 1 := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    have hm : Monotone (fun j : Fin (q + 1) ↦ (r j : ℤ) - j.val) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro j
      have h := hr (Fin.castSucc_lt_succ (i := j))
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have h := hm (Fin.le_last i)
    have h' := hp (Fin.last q)
    simp only [Fin.val_last] at h
    omega

/-- The first exterior site of the split symplectic plateau has content
strictly greater than every retained pair and every unmatched content.
At distance two, the single exterior site lies in the negative row. -/
theorem splitSymplectic_plateau_first_exterior_gap
    {p q n₀ b : ℕ} (central exterior : Multiset ℕ)
    (hcard : central.card = n₀) (hcentral : ∀ x ∈ central, x ≤ n₀ + 1)
    (hexterior : ∀ x ∈ exterior, b ≤ x) (hbound : n₀ + 2 * p + 2 ≤ b)
    (r e : Fin q → ℕ) (hr : StrictMono r) (hrp : ∀ i, r i ≤ p) (he : ∀ i, e i ≤ 1)
    (htie : exterior.count b ≤ 2)
    (hnear : b = n₀ + 2 * p + 2 → exterior.count b = 1 ∧
      ∀ i : Fin q, n₀ + 2 * r i + e i + 2 * (q - i.val) ≤ b) :
    let P := fun j : Fin p ↦ n₀ + 2 * (j.val + 1)
    let Q := fun i : Fin q ↦ n₀ + 2 * r i + e i
    let sites := central + Finset.univ.val.map P + Finset.univ.val.map Q + exterior
    (∀ i : Fin q, (r i : ℝ) - (i.val + 1) + (1 + e i) / 2 < splitSymplecticContent sites b) ∧
      (p : ℝ) - q < splitSymplecticContent sites b := by
  intro P Q sites
  let S := Finset.univ.val.map P
  let T := Finset.univ.val.map Q
  have hc (x) (hx : x ∈ central) : x < b := by have := hcentral x hx; omega
  have hs (x) (hx : x ∈ S) : x < b := by
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
    have := j.isLt
    dsimp only [P]
    omega
  have ht (x) (hx : x ∈ T) : x < b := by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    have := hrp i
    have := he i
    dsimp only [Q]
    omega
  have hl : (sites.filter (· < b)).card = n₀ + p + q := by
    change ((central + S + T + exterior).filter (· < b)).card = _
    rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun x hx' ↦ not_lt_of_ge (hexterior x hx')), add_zero,
      Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.mpr hc,
      Multiset.filter_eq_self.mpr hs, Multiset.filter_eq_self.mpr ht,
      Multiset.card_add, Multiset.card_add, hcard]
    simp [S, T]
  have hcount : sites.count b = exterior.count b := by
    change (central + S + T + exterior).count b = _
    simp only [Multiset.count_add, Multiset.count_eq_zero.mpr (fun h ↦ (lt_irrefl b) (hc b h)),
      Multiset.count_eq_zero.mpr (fun h ↦ (lt_irrefl b) (hs b h)),
      Multiset.count_eq_zero.mpr (fun h ↦ (lt_irrefl b) (ht b h)), zero_add]
  have hg : (b : ℝ) - 1 - ((n₀ : ℝ) + p + q) - ((exterior.count b - 1 : ℕ) : ℝ) / 2 ≤
      splitSymplecticContent sites b := by
    simp only [splitSymplecticContent, hl, hcount, Nat.cast_add]
    exact le_max_right _ _
  have hmax : ((exterior.count b - 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show exterior.count b - 1 ≤ 1 by omega)
  by_cases hb : b = n₀ + 2 * p + 2
  · have hb' : (b : ℝ) = n₀ + 2 * (p : ℝ) + 2 := by exact_mod_cast hb
    have hz : ((exterior.count b - 1 : ℕ) : ℝ) = 0 := by rw [(hnear hb).1, Nat.sub_self, Nat.cast_zero]
    refine ⟨fun i ↦ ?_, by linarith only [hg, hb', hz]⟩
    have h := (hnear hb).2 i
    have hi : (n₀ : ℝ) + 2 * (r i : ℝ) + e i + 2 * ((q : ℝ) - i.val) ≤ b := by
      have h' : ((n₀ + 2 * r i + e i + 2 * (q - i.val) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.le_of_lt i.isLt)] using h'
    linarith only [hg, hb', hz, hi]
  · have hb' : (n₀ : ℝ) + 2 * (p : ℝ) + 3 ≤ b := by
      exact_mod_cast (show n₀ + 2 * p + 3 ≤ b by omega)
    refine ⟨fun i ↦ ?_, by linarith only [hg, hb', hmax]⟩
    have hi : (r i : ℝ) + q ≤ (p : ℝ) + i.val + 1 := by
      exact_mod_cast plateau_position_upper r hr hrp i
    have hj : (e i : ℝ) ≤ 1 := by exact_mod_cast he i
    linarith only [hg, hb', hmax, hi, hj]
end ClassicalFPP
