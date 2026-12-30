import Mathlib.Data.Fin.Tuple.Sort
import Upq.Aq.Compression
import Upq.CompactPieri
import Upq.CasimirIncrement
import Upq.VolumeEntry

/-! # A triangular product applied to a highest vector -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}

namespace Order
variable {i j : Fin (d+1)} {x : (L.power (d+1)).V}
open Function

section
variable (hk : ∀ p q, p < q → (L.power (d+1)).E p q x = 0)

include hk in
theorem diagonal_single (A : Order n) (u : Weight n) (i : Fin (d+1)) (z : ℝ)
    (a : Indices (d+1) n) :
    L.entry a (A.angularOrder.line L u i z x) =
      ((z:ℂ)-u (a i)+(a i).val) • L.entry a x := by
  let y := L.shuffle (swap 0 i) x
  let b := a ∘ swap 0 i
  have hc : A.angularOrder.blockHighest n (L.power d).defining y := by
    intro p q _ hp
    change p < q at hp
    change (L.power (d+1)).E p q y = _
    unfold y
    rw [L.shuffle_equiv,hk p q hp,map_zero]
  have hd (j : Fin n) : (L.power d).component j (A.angularOrder.down (L.power d) u z y) =
      ((z:ℂ)-u j+j.val) • (L.power d).component j y := by
    rw [down_apply,← sum_filter]
    have hh (k : Fin n) (he : k ∈ univ.filter fun k ↦ A.angularOrder.earlier k j) :
        (L.power d).E k j ((L.power d).component k y) = -(L.power d).component j y := by
      rw [hc.component (show A.angularOrder.initialLabel n j from (A.angularOrder.σ.symm j).isLt)
        (mem_filter.mp he).2,if_pos rfl]
    rw [sum_congr rfl hh,sum_const,card_before,← Nat.cast_smul_eq_nsmul ℂ]
    change _ - (j.val:ℂ) • (-_) = _
    module
  have he : L.entry b y = L.entry a x := by
    unfold b y
    rw [← entry_shuffle,shuffle_product,swap_mul_self,shuffle_one]
  rw [line_apply,entry_shuffle,← he]
  change L.entry b (A.angularOrder.down (L.power d) u z y) = _
  have hb : b 0 = a i := by simp [b]
  have hf : Fin.cons (b 0) (Fin.tail b) = b := Fin.cons_self_tail b
  conv_lhs => rw [← hf,entry_cons,hd,map_smul,← entry_cons,hf,hb]
end

/-! ## The successive diagonal factors on an increasing input tuple -/

theorem line_local (A : Order n) (u : Weight n) {l : List (Fin (d+1))}
    (hi : i ∉ l) (a : Indices (d+1) n)
    (ha : ∀ k ∈ l, a i < a k)
    {x y : (L.power (d+1)).V} {c : ℂ}
    (hy : ∀ b : Indices (d+1) n, (∀ k ∈ l, b k = a k) → L.entry b y = c • L.entry b x) (z : ℝ) :
    L.entry a (A.angularOrder.line L u i z y) =
    c • L.entry a (A.angularOrder.line L u i z x) := by
  rw [line_entry,line_entry,hy a (fun _ _ ↦ rfl),smul_sub,smul_comm c,smul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j < a i := (mem_filter.mp hj).2
  rw [hy _ (fun k hk ↦ update_of_ne (by rintro rfl; contradiction) _ _),map_smul,
    smul_add,smul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  split
  · rename_i e
    have hp : p ∉ l := fun h ↦ (ha p h).not_ge (e ▸ hj'.le)
    exact hy _ (fun k hk ↦ by
      rw [Function.comp_apply,swap_apply_of_ne_of_ne
        (by rintro rfl; contradiction) (by rintro rfl; contradiction)])
  · exact (smul_zero c).symm

def diagonalFactor (u : Weight n) (a : Indices d n) (s : Fin d → ℝ) (i : Fin d) : ℂ :=
  (s i:ℂ)-u (a i)+(a i).val

theorem diagonal_list (A : Order n) (u : Weight n) (s : Fin (d+1) → ℝ)
    (hk : ∀ p q, p < q → (L.power (d+1)).E p q x = 0) (a : Indices (d+1) n)
    (l : List (Fin (d+1))) (hl : l.Nodup) (ha : l.Pairwise fun i j ↦ a i < a j) :
    L.entry a (A.angularOrder.sublines L u s l x) =
    (l.map (diagonalFactor u a s)).prod • L.entry a x := by
  induction l generalizing a with
  | nil => simp [sublines]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ha
    have hh (b : Indices (d+1) n) (hb : ∀ k ∈ l, b k = a k) :
        L.entry b (A.angularOrder.sublines L u s l x) =
        (l.map (diagonalFactor u a s)).prod • L.entry b x := by
      have he : l.map (diagonalFactor u b s) = l.map (diagonalFactor u a s) :=
        List.map_congr_left fun k h ↦ by simp [diagonalFactor,hb k h]
      rw [← he]
      apply ih b hl
      exact h₂.imp_of_mem fun {i j} hi hj h ↦ by rwa [hb i hi,hb j hj]
    rw [sublines_apply,A.line_local u hi a h₁ hh,A.diagonal_single hk,
      List.map_cons,List.prod_cons,mul_smul,smul_comm]
    rfl

theorem diagonal_lines (A : Order n) (u : Weight n) (s : Fin d → ℝ)
    {x : (L.power d).V} (hk : ∀ p q, p < q → (L.power d).E p q x = 0)
    {a : Indices d n} (ha : StrictMono a) :
    L.entry a (A.angularOrder.lines L u s x) =
    (∏ i, diagonalFactor u a s i) • L.entry a x := by
  cases d with
  | zero => simp [lines]
  | succ d =>
    have h := A.diagonal_list u s hk a _ (List.nodup_finRange _)
      ((List.pairwise_lt_finRange _).imp fun {_ _} he ↦ ha he)
    rw [lines,List.ofFn_eq_map]
    rw [← List.ofFn_eq_map,Fin.prod_ofFn] at h
    exact h

end Order

section
variable {I J : Indices d n} {x : (L.power d).V}

/-! ## Support of the exterior Pieri vector -/

def boxes (I : Indices d n) : Weight n := ∑ i, box (I i)

theorem boxes_apply (I : Indices d n) (p : Fin n) :
    boxes I p = ∑ i, if p = I i then 1 else 0 := by rw [boxes,Finset.sum_apply]; rfl

theorem boxes_of_injective (h : Function.Injective I) (p : Fin n) :
    boxes I p = if p ∈ Set.range I then 1 else 0 := by
  rw [boxes_apply]
  split
  · rename_i he
    obtain ⟨j,rfl⟩ := he
    simp [h.eq_iff]
  · rename_i hn
    exact sum_eq_zero fun i _ ↦ if_neg fun e ↦ hn ⟨i,e.symm⟩

theorem boxes_prefix (I : Indices d n) (p : Fin n) :
    ∑ k ∈ Iic p, boxes I k = ((univ.filter fun i ↦ I i ≤ p).card : ℤ) := by
  simp only [boxes_apply]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_Iic,sum_boole]

theorem increasing_indices (h : Function.Injective I) :
    ∃ σ : Perm (Fin d), StrictMono (I ∘ σ) := by
  exact ⟨Tuple.sort I, (Tuple.monotone_sort I).strictMono_of_injective
    (h.comp (Tuple.sort I).injective)⟩

namespace Space

theorem entry_weight (hx : x ∈ (L.power d).weight γ) (I : Indices d n) :
    L.entry I x ∈ L.weight (γ - boxes I) := by
  intro p
  have e := congrArg (L.entry I) (hx p)
  rw [entry_unit,map_smul] at e
  rw [Pi.sub_apply,Int.cast_sub,sub_smul,eq_sub_iff_add_eq,boxes_apply,Int.cast_sum,sum_smul]
  refine Eq.trans ?_ e
  congr 1
  apply sum_congr rfl
  intro k _
  split_ifs with h
  · rw [h,Function.update_eq_self,Int.cast_one,one_smul]
  · simp

theorem entry_le (hl : L.Simple (γ - boxes I)) (hi : StrictMono I)
    (hx : x ∈ (L.power d).weight γ) (hj : StrictMono J) (hn : L.entry J x ≠ 0) :
    J ≤ I := by
  intro k
  by_contra! h
  have e := External.dominance hl (entry_weight hx J) hn (I k)
  simp only [Pi.sub_apply,sum_sub_distrib,boxes_prefix] at e
  have ha : Iic k ⊆ univ.filter fun i ↦ I i ≤ I k :=
    fun _ ht ↦ mem_filter.mpr ⟨mem_univ _,hi.monotone (mem_Iic.mp ht)⟩
  have hb : (univ.filter fun i ↦ J i ≤ I k) ⊆ Iio k :=
    fun _ ht ↦ mem_Iio.mpr (hj.lt_iff_lt.mp (lt_of_le_of_lt (mem_filter.mp ht).2 h))
  have ha' := card_le_card ha
  have hb' := card_le_card hb
  rw [Fin.card_Iic] at ha'
  rw [Fin.card_Iio] at hb'
  omega

end Space

/-! ## Nonvanishing of the principal alternating entry -/

def removal (γ : Weight n) (p : Fin n) : ℤ := n + 2 * (γ p - 1 - p.val)

theorem casimir_boxes (γ : Weight n) (hi : StrictMono I) :
    casimirValue γ - casimirValue (γ - boxes I) = ((∑ i, removal γ (I i) : ℤ) : ℂ) := by
  induction d with
  | zero => simp [boxes]
  | succ d ih =>
    let J : Indices d n := I ∘ Fin.succ
    have hj : StrictMono J := hi.comp (Fin.strictMono_succ)
    have hu : boxes I = box (I 0) + boxes J := by rw [boxes,Fin.sum_univ_succ]; rfl
    have hz : boxes J (I 0) = 0 := by
      rw [boxes_of_injective hj.injective,if_neg]
      rintro ⟨j,hj'⟩
      exact (hi (Fin.succ_pos j)).ne hj'.symm
    have ha := casimir_increment (γ - boxes J - box (I 0)) (I 0)
    rw [sub_add_cancel,Pi.sub_apply,Pi.sub_apply,hz,sub_zero,show box (I 0) (I 0) = 1 by simp [box]] at ha
    rw [hu,add_comm (box _),← sub_sub,← sub_add_sub_cancel (casimirValue γ) (casimirValue (γ - boxes J)),
      ih hj,ha,Fin.sum_univ_succ,Int.cast_add]
    change _ = ((removal γ (I 0):ℤ):ℂ) + ((∑ i,removal γ (J i) : ℤ) : ℂ)
    rw [add_comm]
    simp [removal]

theorem boxes_unique (ha : Antitone γ) (hi : StrictMono I) (hj : StrictMono J) (he : J ≤ I)
    (hc : casimirValue (γ - boxes I) = casimirValue (γ - boxes J)) : J = I := by
  have hr : StrictAnti (removal γ) := by
    intro i j hij
    have := ha hij.le
    unfold removal
    omega
  have hu := casimir_boxes γ hi
  rw [hc,casimir_boxes γ hj] at hu
  have hsum := Int.cast_injective (α := ℂ) hu
  funext k
  by_contra h
  have ht := sum_lt_sum (s := univ) (fun i _ ↦ hr.antitone (he i))
    ⟨k,mem_univ _,hr (lt_of_le_of_ne (he k) h)⟩
  exact ht.ne hsum.symm

namespace Space

theorem Signed.sort_entry (hs : L.Signed (d := d) (-1) x) (hn : L.entry J x ≠ 0) :
    ∃ σ : Perm (Fin d), StrictMono (J ∘ σ) ∧ L.entry (J ∘ σ) x ≠ 0 := by
  obtain ⟨σ,hσ⟩ := increasing_indices (show Function.Injective J by
    by_contra h; exact hn (hs.repeated h))
  refine ⟨σ,hσ,?_⟩
  rw [← L.entry_shuffle,hs.permuted,map_smul]
  rcases parity_cases σ with h|h <;> simpa [h] using hn

theorem greatest_entry (hl : L.Simple (γ - boxes I)) (ha : Antitone γ) (hi : StrictMono I)
    (hx : x ∈ (L.power d).weight γ) (hs : L.Signed (d := d) (-1) x)
    (hk : ∀ p q, p < q → (L.power d).E p q x = 0) (hn : x ≠ 0) :
    L.entry I x ≠ 0 := by
  classical
  let s := univ.filter fun a : Indices d n ↦ L.entry a x ≠ 0
  have he : s.Nonempty := by
    by_contra h
    apply hn
    apply L.entries_ext
    intro a
    rw [map_zero]
    by_contra hn'
    exact h ⟨a,mem_filter.mpr ⟨mem_univ _,hn'⟩⟩
  obtain ⟨a,ha',hm⟩ := exists_max_image s (fun a ↦ ∑ k,(a k).val) he
  obtain ⟨σ,hj,hne⟩ := hs.sort_entry (mem_filter.mp ha').2
  let J : Indices d n := a ∘ σ
  have hp (p q : Fin n) (hpq : p < q) : L.E p q (L.entry J x) = 0 := by
    have hz := congrArg (L.entry J) (hk p q hpq)
    rw [L.entry_unit,map_zero,sum_eq_zero,add_zero] at hz
    · exact hz
    intro k _
    split
    · rename_i e
      by_contra h
      have hum := hm _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [← Equiv.sum_comp σ (fun i ↦ (a i).val)] at hum
      refine (not_lt_of_ge hum) (sum_lt_sum ?_ ⟨k,mem_univ _,?_⟩)
      · intro i _
        change (J i).val ≤ _
        rw [Function.update_apply]
        split
        · subst i; rw [← e]; exact hpq.le
        · exact le_rfl
      · rw [Function.update_self]
        change (J k).val < _
        rw [← e]; exact hpq
    · rfl
  have hc := quadratic_highest hl.rational (entry_weight hx J) hp
  rw [hl.quadratic] at hc
  have hj' : J = I := boxes_unique ha hi hj (entry_le hl hi hx hj hne) (smul_left_injective ℂ hne hc)
  exact hj' ▸ (show L.entry J x ≠ 0 from hne)

end Space
end

end Upq.Angular

end
