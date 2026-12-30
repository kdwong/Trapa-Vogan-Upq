import Upq.BlockEquality
import Upq.ReductionSteps

/-! # The choice of the two initial intervals in Lemma 2.2 -/

noncomputable section
open Finset ClassicalFPP
namespace Upq.Blocks
variable {p q n : ℕ}

theorem above_length {f : Fin q → Fin n} (hf : Antitone f) (k : ℕ) (i : Fin q) :
    k < (f i).val ↔ i.val < (above f k).card := by
  constructor
  · intro hi
    have h : Iic i ⊆ above f k := fun j hj ↦ mem_above.mpr
      (lt_of_lt_of_le hi (show (f i).val ≤ (f j).val from hf (mem_Iic.mp hj)))
    apply Nat.lt_of_succ_le
    simpa only [Fin.card_Iic] using card_le_card h
  · intro hi
    by_contra hk
    have h : above f k ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      exact lt_of_not_ge fun hij ↦ hk ((mem_above.mp hj).trans_le (hf hij))
    exact hi.not_ge (by simpa only [Fin.card_Iio] using card_le_card h)

theorem upper_choice (τ : Dominant p q) :
    (∃ a : ℤ, TopConstant τ.val a) ∨ ∃ (k : Fin p) (a : ℤ), 0 < k.val ∧
      (∀ i : Fin p, i.val < k.val → τ.val.top i = a) ∧ τ.val.top k < a ∧
      (∀ i, τ.val.top i ≤ a) := by
  by_cases hp : p = 0
  · exact .inl ⟨0, fun i ↦ False.elim (by have := i.isLt; omega)⟩
  let z : Fin p := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := τ.property.2.2.1 z
  have hb (i) : τ.val.top i ≤ a := (τ.property.1 (show z ≤ i from Nat.zero_le _)).trans_eq ha
  let S := univ.filter fun i ↦ τ.val.top i < a
  by_cases hS : S.Nonempty
  · let k := S.min' hS
    have hk : τ.val.top k < a := (mem_filter.mp (min'_mem S hS)).2
    refine .inr ⟨k, a, ?_, ?_, hk, hb⟩
    · by_contra! h
      have he : k = z := Fin.ext (Nat.eq_zero_of_le_zero h)
      exact hk.ne (he.symm ▸ ha)
    · intro i hi
      exact (hb i).eq_or_lt.resolve_right fun h ↦
        (show i < k from hi).not_ge (min'_le S i (mem_filter.mpr ⟨mem_univ _, h⟩))
  · exact .inl ⟨a, fun i ↦ (hb i).eq_or_lt.resolve_right
      (fun h ↦ hS ⟨i, mem_filter.mpr ⟨mem_univ _,h⟩⟩)⟩

theorem lower_choice (τ : Dominant p q) (t : ℕ) : ∃ b : ℤ,
    (∀ j : Fin q, j.val < t → (b : ℝ) ≤ τ.val.bottom j) ∧
    (∀ h : t < q, τ.val.bottom ⟨t,h⟩ = b) ∧
    (∀ j : Fin q, t ≤ j.val → τ.val.bottom j ≤ b) := by
  by_cases ht : t < q
  · obtain ⟨b,hb⟩ := τ.property.2.2.2 ⟨t,ht⟩
    refine ⟨b, fun j hj ↦ ?_, fun _ ↦ hb, fun j hj ↦ ?_⟩
    · exact hb.symm.trans_le (τ.property.2.1 (show j ≤ ⟨t,ht⟩ from hj.le))
    · exact (τ.property.2.1 (show (⟨t,ht⟩ : Fin q) ≤ j from hj)).trans_eq hb
  · obtain ⟨m,hm⟩ := Finite.exists_ge τ.val.bottom
    obtain ⟨b,hb⟩ := exists_int_lt m
    exact ⟨b, fun j _ ↦ hb.le.trans (hm j), fun h ↦ False.elim (ht h),
      fun j h ↦ False.elim (by omega)⟩

theorem segment_of_equality (D : Datum) (d : UnitaryBlockDatum D.p D.q) (hd : d.IsValid)
    (h : Equality d D.τ.val) (hc : ∀ k, D.Cut (above (label d) k)) :
    (∃ a : ℤ, TopConstant D.τ.val a) ∨
      ∃ C : Segment D.τ.val, D.Cut (initial D.p D.q C.k.val C.t) := by
  rcases upper_choice D.τ with ht | ⟨k,a,hk,hpre,hdrop,hbound⟩
  · exact .inl ht
  let u := d.topBlock k
  let t := (above d.bottomBlock u.val).card
  have hfirst (i) (hi : i < k) : d.topBlock i ≠ d.topBlock k := fun he ↦
    hdrop.ne ((h.topConstant i k he).symm.trans (hpre i hi))
  have htop (i) : u.val < (d.topBlock i).val ↔ i.val < k.val := by
    constructor
    · intro hi
      exact lt_of_not_ge fun hki ↦ hi.not_ge (hd.2.2.2.2.1 (show k ≤ i from hki))
    · intro hi
      exact show u < d.topBlock i from
        lt_of_le_of_ne (hd.2.2.2.2.1 (show i ≤ k from hi.le)) (hfirst i hi).symm
  have hbot := above_length hd.2.2.2.2.2.1 u.val
  have heq : above (label d) u.val = initial D.p D.q k.val t := by
    ext i
    rcases i with i | j
    · rw [mem_above, mem_initial_top]; exact htop i
    · rw [mem_above, mem_initial_bottom]; exact hbot j
  obtain ⟨b,hbef,hboundary,haft⟩ := lower_choice D.τ t
  have ht : t ≤ D.q := by
    simpa only [Fintype.card_fin, t] using card_le_univ (above d.bottomBlock u.val)
  have hcompare (ht' : t < D.q) :
      (b : ℝ) + D.q - 1 - 2*t ≤ D.τ.val.top k + D.p - 1 - 2*k.val + 1 := by
    let j : Fin D.q := ⟨t,ht'⟩
    have hle : d.bottomBlock j ≤ d.topBlock k := le_of_not_gt fun hj ↦
      (lt_irrefl t) ((hbot j).mp hj)
    have hu := first_top_bound d hd k hfirst _ (h.topChoice k)
    have hl := bottom_bound d hd j _ (h.bottomChoice j)
    have hb : D.τ.val.bottom j = b := hboundary ht'
    have hj : j.val = t := rfl
    rw [hb, hj] at hl
    linarith [(edge_increasing d hd).monotone hle]
  refine .inr ⟨⟨k,t,a,b,hk,ht,hpre,hdrop,hbound,hbef,hboundary,haft,hcompare⟩, ?_⟩
  exact heq ▸ hc u.val

end Upq.Blocks
