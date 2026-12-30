import Upq.RootNorm

/-! # Section 2. The half ℓ¹-distance and the roots in (1) -/

noncomputable section
open ClassicalFPP Finset
namespace Upq

abbrev Index (p q : ℕ) := Fin p ⊕ Fin q
variable {p q : ℕ}

def entry (μ : UnitaryWeight p q) : Index p q → ℝ := Sum.elim μ.top μ.bottom

@[simp] theorem entry_top (μ : UnitaryWeight p q) (i : Fin p) :
    entry μ (.inl i) = μ.top i := rfl

@[simp] theorem entry_bottom (μ : UnitaryWeight p q) (j : Fin q) :
    entry μ (.inr j) = μ.bottom j := rfl

theorem entry_injective : Function.Injective (entry (p := p) (q := q)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have hac : a = c := funext fun i ↦ congrFun h (.inl i)
  have hbd : b = d := funext fun j ↦ congrFun h (.inr j)
  rw [hac, hbd]

theorem entry_integral (μ : Dominant p q) (i : Index p q) :
    ∃ a : ℤ, entry μ.val i = a :=
  match i with
  | .inl j => μ.property.2.2.1 j
  | .inr j => μ.property.2.2.2 j

def total (μ : UnitaryWeight p q) : ℝ := ∑ i, entry μ i

def delta (μ τ : UnitaryWeight p q) : ℝ := (∑ i, |entry μ i - entry τ i|) / 2

/-- Transfer a unit from j to i, allowing both compact and noncompact roots. -/
def transfer (τ : UnitaryWeight p q) (i j : Index p q) : UnitaryWeight p q :=
  let a := fun k ↦ entry τ k + (if k = i then 1 else 0) - (if k = j then 1 else 0)
  ⟨fun k ↦ a (.inl k), fun k ↦ a (.inr k)⟩

@[simp] theorem entry_transfer (τ : UnitaryWeight p q) (i j k : Index p q) :
    entry (transfer τ i j) k =
      entry τ k + (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  cases k <;> rfl

@[simp] theorem transfer_same (τ : UnitaryWeight p q) (i : Index p q) :
    transfer τ i i = τ := by
  apply entry_injective
  funext k
  simp

@[simp] theorem transfer_up (τ : UnitaryWeight p q) (i j : Fin p) :
    transfer τ (.inl i) (.inl j) = upper τ i j := by
  apply entry_injective
  funext k
  cases k <;> simp [transfer, upper, move]

@[simp] theorem transfer_down (τ : UnitaryWeight p q) (i j : Fin q) :
    transfer τ (.inr i) (.inr j) = lower τ i j := by
  apply entry_injective
  funext k
  cases k <;> simp [transfer, lower, move]

@[simp] theorem transfer_plus (τ : UnitaryWeight p q) (i : Fin p) (j : Fin q) :
    transfer τ (.inl i) (.inr j) = τ.shift .plus i j := by
  apply entry_injective
  funext k
  cases k <;> simp [transfer, UnitaryWeight.shift]

@[simp] theorem transfer_minus (τ : UnitaryWeight p q) (i : Fin p) (j : Fin q) :
    transfer τ (.inr j) (.inl i) = τ.shift .minus i j := by
  apply entry_injective
  funext k
  cases k <;> simp [transfer, UnitaryWeight.shift, sub_eq_add_neg] <;> split <;> simp

theorem total_transfer (τ : UnitaryWeight p q) (i j : Index p q) :
    total (transfer τ i j) = total τ := by
  simp [total, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem delta_transfer (τ : UnitaryWeight p q) {i j : Index p q} (h : i ≠ j) :
    delta (transfer τ i j) τ = 1 := by
  have he (k : Index p q) :
      |entry (transfer τ i j) k - entry τ k| =
        (if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0) := by
    by_cases hi : k = i
    · subst k
      simp [h]
    by_cases hj : k = j
    · subst k
      simp [h.symm, sub_eq_add_neg, add_assoc]
    simp [hi, hj]
  unfold delta
  rw [sum_congr rfl (fun k _ ↦ he k), sum_add_distrib]
  norm_num

private theorem one_positive_part {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∀ i, ∃ a : ℤ, f i = a) (hs : ∑ i, f i = 0) (ha : ∑ i, |f i| = 2) :
    ∃ i : ι, 0 < f i ∧ ∀ k, (|f k| + f k) / 2 = if k = i then 1 else 0 := by
  let g := fun k ↦ (|f k| + f k) / 2
  have hg : ∑ k, g k = 1 := by
    unfold g
    rw [← Finset.sum_div, sum_add_distrib, hs, ha]
    norm_num
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hg one_ne_zero)
  have hpos : 0 < f i := by
    by_contra! hn
    exact hi (by simp [g, abs_of_nonpos hn])
  have hone : 1 ≤ f i := by
    obtain ⟨a, he⟩ := hf i
    rw [he] at hpos ⊢
    exact_mod_cast (show 1 ≤ a from Int.add_one_le_of_lt (by exact_mod_cast hpos))
  let d := fun k ↦ if k = i then (1 : ℝ) else 0
  have hle (k : ι) (_ : k ∈ univ) : d k ≤ g k := by
    by_cases h : k = i
    · subst k
      simp only [d, g, if_true, abs_of_pos hpos]
      linarith
    · simp only [d, g, if_neg h]
      linarith [neg_le_abs (f k)]
  have hd : ∑ k, d k = 1 := by simp [d]
  exact ⟨i, hpos, fun k ↦ ((sum_eq_sum_iff_of_le hle).mp
    (hd.trans hg.symm) k (mem_univ _)).symm⟩

theorem transfer_of_delta_one (μ τ : Dominant p q) (ht : total μ.val = total τ.val)
    (hd : delta μ.val τ.val = 1) :
    ∃ i j : Index p q, i ≠ j ∧ μ.val = transfer τ.val i j := by
  let f := fun k ↦ entry μ.val k - entry τ.val k
  have hf (i) : ∃ a : ℤ, f i = a := by
    obtain ⟨a, ha⟩ := entry_integral μ i
    obtain ⟨b, hb⟩ := entry_integral τ i
    exact ⟨a - b, by simp [f, ha, hb]⟩
  have hs : ∑ i, f i = 0 := by
    unfold f
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr ht
  have ha : ∑ i, |f i| = 2 := by
    change (∑ i, |f i|) / 2 = 1 at hd
    linarith
  obtain ⟨i, hi, hpi⟩ := one_positive_part f hf hs ha
  obtain ⟨j, hj, hpj⟩ := one_positive_part (fun k ↦ -f k)
    (fun k ↦ by obtain ⟨a, h⟩ := hf k; exact ⟨-a, by simp [h]⟩)
    (by rw [sum_neg_distrib, hs, neg_zero]) (by simpa using ha)
  refine ⟨i, j, ?_, entry_injective ?_⟩
  · intro h
    subst j
    linarith
  · funext k
    rw [entry_transfer, ← hpi k, ← hpj k, abs_neg]
    unfold f
    ring

theorem First.as_transfer {τ μ : UnitaryWeight p q} (h : First τ μ) :
    ∃ i j : Index p q, i ≠ j ∧ μ = transfer τ i j := by
  rcases h with ⟨i, j, rfl | rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨.inl i, .inr j, by simp, (transfer_plus _ _ _).symm⟩
  · exact ⟨.inr j, .inl i, by simp, (transfer_minus _ _ _).symm⟩
  · exact ⟨.inl i, .inl j, by simpa using hij.ne, (transfer_up _ _ _).symm⟩
  · exact ⟨.inr i, .inr j, by simpa using hij.ne, (transfer_down _ _ _).symm⟩

theorem Datum.first_of_transfer (D : Datum) {μ : D.Weight} (ho : D.G.Occurs D.X μ)
    {i j : Index D.p D.q} (hne : i ≠ j) (he : μ.val = transfer D.τ.val i j) :
    First D.τ.val μ.val := by
  rcases i with i | i <;> rcases j with j | j
  · rw [transfer_up] at he
    rcases lt_or_gt_of_ne (show i ≠ j from fun h ↦ hne (congrArg Sum.inl h)) with h | h
    · exact .inr (.inl ⟨i, j, h, he⟩)
    · exact (D.no_upper_negative_root h he ho).elim
  · exact .inl ⟨i, j, .inl (he.trans (transfer_plus _ _ _))⟩
  · exact .inl ⟨j, i, .inr (he.trans (transfer_minus _ _ _))⟩
  · rw [transfer_down] at he
    rcases lt_or_gt_of_ne (show i ≠ j from fun h ↦ hne (congrArg Sum.inr h)) with h | h
    · exact .inr (.inr ⟨i, j, h, he⟩)
    · exact (D.no_lower_negative_root h he ho).elim

/-- Distance one is equivalent to (1) for occurring types of equal total weight. -/
theorem Datum.first_iff_delta_one (D : Datum) {μ : D.Weight}
    (ho : D.G.Occurs D.X μ) (ht : total μ.val = total D.τ.val) :
    First D.τ.val μ.val ↔ delta μ.val D.τ.val = 1 := by
  constructor
  · intro h
    obtain ⟨i, j, hne, he⟩ := h.as_transfer
    rw [he]
    exact delta_transfer _ hne
  · intro hd
    obtain ⟨i, j, hne, he⟩ := transfer_of_delta_one μ D.τ ht hd
    exact D.first_of_transfer ho hne he

end Upq
