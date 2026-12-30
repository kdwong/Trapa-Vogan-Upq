import Upq.Aq.Project

/-! # Expanding a marked edge across the middle column -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}
open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}
variable {Z W : Angular.Row → ℂ} {B : ℤ → ℤ → ℂ}
variable {i j k : Fin q} {g h : Pos q}

theorem Layout.mid_sum (hs : Layout (U ++ c :: V) s) (f : ℤ → ℂ) :
    ∑ x : Middle c, f x.val =
      ∑ i, if (s i).1 = (U.length:ℤ) then f (s i).2 else 0 := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun i hi ↦ (⟨(s i).2,Multiset.mem_toFinset.mpr
    (hs.middle i (mem_filter.mp hi).2)⟩ : Middle c))
  · intros; exact mem_univ _
  · intro i hi j hj h
    exact hs.injective (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      (congrArg Subtype.val h))
  · intro x _
    have hm : ((U.length:ℤ),x.val) ∈ enum s := by
      rw [hs,cells_append,zero_add,cells_cons]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_map.mpr ⟨x.val,Multiset.mem_toFinset.mp x.property,rfl⟩))))
    obtain ⟨i,hi⟩ := mem_enum.mp hm
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hi⟩,Subtype.ext (congrArg Prod.snd hi)⟩
  intros; rfl

theorem Layout.mid_sum₂ (hs : Layout (U ++ c :: V) s) (f : ℤ → ℤ → ℂ) :
    ∑ x : Middle c, ∑ y : Middle c, f x.val y.val =
      ∑ g, ∑ h, if (s g).1 = (U.length:ℤ) ∧ (s h).1 = (U.length:ℤ) then
        f (s g).2 (s h).2 else 0 := by
  rw [hs.mid_sum (fun x ↦ ∑ y : Middle c, f x y.val)]
  apply sum_congr rfl
  intro g _
  by_cases he : (s g).1 = (U.length:ℤ)
  · simp only [he,if_true,true_and,hs.mid_sum]
  simp [he]

def Active (m : Multiset ℤ) (a : ℤ) (i : Fin q) (g h : Pos q) (s : Table q) :=
  Fits m s ∧ Bypass a s i ∧ (s g).1 = a ∧ (s h).1 = a

def factor (W : Angular.Row → ℂ) (s : Table q) (i : Fin q) :=
  valAt W (upperAt s i).2 (lowerAt s i).2

def route (W : Angular.Row → ℂ) (B : ℤ → ℤ → ℂ) (i : Fin q) (g h : Pos q) (s : Table q) :=
  valAt W (upperAt s i).2 (s g).2 * B (s g).2 (s h).2 * valAt W (s h).2 (lowerAt s i).2 *
    ∏ j ∈ univ.erase i, factor W s j

def marked (m : Multiset ℤ) (a : ℤ) (W : Angular.Row → ℂ) (B : ℤ → ℤ → ℂ)
    (i : Fin q) (g h : Pos q) (s : Table q) : ℂ :=
  if Active m a i g h s then route W B i g h s else 0

structure Sides (U V : Columns) (c : Column) : Prop where
  before : ∀ j ∈ U, c.low ≤ j.low
  after : ∀ j ∈ V, j.high ≤ c.high

theorem Sides.route_sum (l : Sides U V c) (hs : Layout (U ++ c :: V) s)
    (hf : Fits m s) (hd : (block c Z).det ≠ 0) (i : Fin q) :
    ∑ g, ∑ h, marked m U.length (patched c Z) (kernel c Z) i g h s =
      if Bypass U.length s i then weight (patched c Z) (labels s) else 0 := by
  by_cases hb : Bypass U.length s i
  · rw [if_pos hb,weight_labels]
    obtain ⟨d,hj,he⟩ := hs.before (.inl i) hb.1
    have hx : c.low ≤ (upperAt s i).2 := (l.before _ hj).trans (Column.mem_entries.mp he).1
    have hs' : Layout ((U ++ [c]) ++ V) s := by simpa
    have hy : ((U ++ [c]).length:ℤ) ≤ (lowerAt s i).1 := by simpa using hb.2
    obtain ⟨e,hk,he'⟩ := hs'.after (.inr i) hy
    have hy' : (lowerAt s i).2 ≤ c.high := (Column.mem_entries.mp he').2.trans (l.after _ hk)
    change _ = ∏ j, factor (patched c Z) s j
    rw [← mul_prod_erase _ (factor (patched c Z) s) (mem_univ i)]
    conv_rhs => arg 1; unfold factor; rw [patch_cross hd _ _ hx hy',hs.mid_sum₂
      (fun x y ↦ valAt (patched c Z) (upperAt s i).2 x * kernel c Z x y *
        valAt (patched c Z) y (lowerAt s i).2)]
    simp only [sum_mul,marked,Active,hf,hb,true_and,route,ite_mul,zero_mul]
  simp [marked,Active,hb]

theorem Sides.all_routes (l : Sides U V c) (hs : Layout (U ++ c :: V) s)
    (hd : (block c Z).det ≠ 0) :
    ∑ i, ∑ g, ∑ h, marked (opens 0 (U ++ c :: V)) U.length (patched c Z) (kernel c Z) i g h s =
      if Fits (opens 0 (U ++ c :: V)) s then
        ((excess U - c.s : ℤ):ℂ) * weight (patched c Z) (labels s) else 0 := by
  by_cases hf : Fits (opens 0 (U ++ c :: V)) s
  · have hm : Matches (U ++ c :: V) s := ⟨hs,hf⟩
    rw [if_pos hf,← hm.bypass]
    simp only [l.route_sum hs hf hd,tally,Int.cast_sum,Int.cast_ite,Int.cast_one,
      Int.cast_zero,sum_mul,ite_mul,one_mul,zero_mul]
  simp [marked,Active,hf]

/-! ## A sign-reversing involution on a class of summands -/

theorem odd_sum [Fintype α] [DecidableEq α] (τ : Perm α) (F : Perm α → ℂ)
    (h : ε τ = -1) (hf : ∀ σ, F (σ*τ) = F σ) : ∑ σ, ε σ * F σ = 0 := by
  have he := Equiv.sum_comp (Equiv.mulRight τ) (fun σ ↦ ε σ * F σ)
  change (∑ σ, ε (σ*τ) * F (σ*τ)) = _ at he
  simp only [hf,ε_mul,h,mul_neg,neg_mul,mul_one,sum_neg_distrib] at he
  exact neg_eq_self.mp he

theorem cancel (s : Table q) (τ : Perm (Pos q))
    (hs : ε τ = -1) (hinv : τ*τ = 1)
    (ha : ∀ v, Active m a i g h v →
        Active m a i g h (v ∘ τ) ∧ route W B i g h (v ∘ τ) = route W B i g h v) :
    ∑ σ : Perm (Pos q), ε σ * marked m a W B i g h (s ∘ σ) = 0 := by
  apply odd_sum τ (fun σ ↦ marked m a W B i g h (s ∘ σ)) hs
  intro σ
  change marked _ _ _ _ _ _ _ ((s ∘ σ) ∘ τ) = _
  by_cases he : Active m a i g h (s ∘ σ)
  · obtain ⟨h₁,h₂⟩ := ha _ he
    rw [marked,marked,if_pos h₁,if_pos he,h₂]
  have hn : ¬Active m a i g h ((s ∘ σ) ∘ τ) := by
    intro hx
    have ht : (s ∘ σ) ∘ τ ∘ τ = s ∘ σ := by
      change (s ∘ σ) ∘ (τ*τ : Perm _) = _
      rw [hinv]
      rfl
    exact he (ht ▸ (ha _ hx).1)
  rw [marked,marked,if_neg hn,if_neg he]

theorem swap_invol (x y : α) [DecidableEq α] :
    (swap x y : Perm α) * swap x y = 1 := by ext a; exact congrArg (fun e : Perm α ↦ e a) (swap_swap x y)

theorem Active.lt (ha : Active m a i g h s) : (upperAt s i).1 < a := ha.2.1.1
theorem Active.gt (ha : Active m a i g h s) : a < (lowerAt s i).1 :=
  lt_of_lt_of_le (by omega) ha.2.1.2
theorem Active.rise (ha : Active m a i g h s) (j : Fin q) :
    (upperAt s j).1 < (lowerAt s j).1 := ha.1.2 j

theorem route_rest (s v : Table q)
    (hij : j ≠ i) (h₁ : ∀ r, r ≠ i → r ≠ j → factor W v r = factor W s r)
    (h₂ : valAt W (upperAt v i).2 (v g).2 * B (v g).2 (v h).2 * valAt W (v h).2 (lowerAt v i).2 *
         factor W v j =
       valAt W (upperAt s i).2 (s g).2 * B (s g).2 (s h).2 * valAt W (s h).2 (lowerAt s i).2 *
         factor W s j) : route W B i g h v = route W B i g h s := by
  have hj : j ∈ univ.erase i := by simp [hij]
  rw [route,route,← mul_prod_erase _ _ hj,← mul_prod_erase _ (factor W s) hj,
    ← mul_assoc,← mul_assoc,h₂]
  apply congrArg
  apply prod_congr rfl
  exact fun r hr ↦ h₁ r (mem_erase.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1

/-! ## Cancellation by exchanging openers or closers -/

def crossSum (m : Multiset ℤ) (a : ℤ) (W : Angular.Row → ℂ) (B : ℤ → ℤ → ℂ)
    (i : Fin q) (g h : Pos q) (s : Table q) :=
  ∑ σ : Perm (Pos q), ε σ * marked m a W B i g h (s ∘ σ)

theorem cross_impossible (hn : ∀ s, ¬ Active m a i g h s) : crossSum m a W B i g h s = 0 := by
  simp [crossSum,marked,hn]

theorem left_exchange (s : Table q) (i j : Fin q) :
    left (s ∘ swap (Sum.inl i) (Sum.inl j)) = left s := by
  rw [left,left,← enum_comp (swap i j) (fun r ↦ (upperAt s r).1)]
  apply congrArg enum
  funext r
  by_cases hi : r = i
  · subst r; simp [upperAt]
  by_cases hj : r = j
  · subst r; simp [upperAt]
  simp [upperAt,swap_apply_of_ne_of_ne hi hj,swap_apply_of_ne_of_ne
    (show (Sum.inl r : Pos q) ≠ Sum.inl i by simpa) (show (Sum.inl r : Pos q) ≠ Sum.inl j by simpa)]

theorem opening_swap : crossSum m a W B i (.inr j) h s = 0 := by
  by_cases hji : j = i
  · subst j
    apply cross_impossible
    intro v hv
    exact (ne_of_gt hv.gt) hv.2.2.1
  let τ : Perm (Pos q) := swap (.inl i) (.inl j)
  apply cancel s τ (ε_swap (by simpa using Ne.symm hji)) (swap_invol _ _)
  intro v hv
  have hg : (lowerAt v j).1 = a := hv.2.2.1
  have hl : (upperAt v j).1 < a := (hv.rise j).trans_eq hg
  have hh : τ h = h := swap_apply_of_ne_of_ne
    (fun he ↦ hv.lt.ne (by subst h; exact hv.2.2.2)) (fun he ↦ hl.ne (by subst h; exact hv.2.2.2))
  have h₁ : upperAt (v ∘ τ) i = upperAt v j := by simp [τ,upperAt]
  have h₂ : upperAt (v ∘ τ) j = upperAt v i := by simp [τ,upperAt]
  have h₃ (r : Fin q) : lowerAt (v ∘ τ) r = lowerAt v r := by
    exact congrArg v (swap_apply_of_ne_of_ne (by simp) (by simp))
  have h₄ (r : Fin q) (hi : r ≠ i) (hj : r ≠ j) :
      upperAt (v ∘ τ) r = upperAt v r :=
    congrArg v (swap_apply_of_ne_of_ne (by simpa) (by simpa))
  constructor
  · refine ⟨⟨(left_exchange v i j).trans hv.1.1,?_⟩,⟨by rw [h₁]; exact hl,
      by rw [h₃]; exact hv.2.1.2⟩,(congrArg Prod.fst (h₃ j)).trans hg,by
        rw [Function.comp_apply,hh]; exact hv.2.2.2⟩
    intro r
    rw [h₃]
    by_cases hi : r = i
    · subst r; rw [h₁]; exact hl.trans hv.gt
    by_cases hj : r = j
    · subst r; rw [h₂,hg]; exact hv.lt
    rw [h₄ r hi hj]; exact hv.rise _
  apply route_rest v _ hji
  · intro r hi hj
    rw [factor,factor,h₃,h₄ _ hi hj]
  change valAt _ _ (lowerAt (v ∘ τ) j).2 * B (lowerAt (v ∘ τ) j).2 _ * _ * _ =
    valAt _ _ (lowerAt v j).2 * B (lowerAt v j).2 _ * _ * _
  rw [factor,factor,h₁,h₂,h₃,h₃,Function.comp_apply,hh]
  ring

theorem closing_swap : crossSum m a W B i g (.inl j) s = 0 := by
  by_cases hji : j = i
  · subst j
    apply cross_impossible
    intro v hv
    exact hv.lt.ne hv.2.2.2
  let τ : Perm (Pos q) := swap (.inr i) (.inr j)
  apply cancel s τ (ε_swap (by simpa using Ne.symm hji)) (swap_invol _ _)
  intro v hv
  have hh : (upperAt v j).1 = a := hv.2.2.2
  have hr : a < (lowerAt v j).1 := hh.symm.trans_lt (hv.rise j)
  have hg : τ g = g := swap_apply_of_ne_of_ne
    (fun he ↦ hv.gt.ne' (by subst g; exact hv.2.2.1)) (fun he ↦ hr.ne' (by subst g; exact hv.2.2.1))
  have h₁ : lowerAt (v ∘ τ) i = lowerAt v j := by simp [τ,lowerAt]
  have h₂ : lowerAt (v ∘ τ) j = lowerAt v i := by simp [τ,lowerAt]
  have h₃ (r : Fin q) : upperAt (v ∘ τ) r = upperAt v r := by
    exact congrArg v (swap_apply_of_ne_of_ne (by simp) (by simp))
  have h₄ (r : Fin q) (hi : r ≠ i) (hj : r ≠ j) :
      lowerAt (v ∘ τ) r = lowerAt v r :=
    congrArg v (swap_apply_of_ne_of_ne (by simpa) (by simpa))
  have he : left (v ∘ τ) = left v := by unfold left; simp only [h₃]
  constructor
  · refine ⟨⟨he.trans hv.1.1,?_⟩,⟨by rw [h₃]; exact hv.lt,by rw [h₁]; omega⟩,
      by rw [Function.comp_apply,hg]; exact hv.2.2.1,
      (congrArg Prod.fst (h₃ j)).trans hh⟩
    intro r
    rw [h₃]
    by_cases hi : r = i
    · subst r; rw [h₁]; exact hv.lt.trans hr
    by_cases hj : r = j
    · subst r; rw [h₂,hh]; exact hv.gt
    rw [h₄ r hi hj]; exact hv.rise _
  apply route_rest v _ hji
  · intro r hi hj
    rw [factor,factor,h₃,h₄ _ hi hj]
  change _ * B _ (upperAt (v ∘ τ) j).2 * valAt _ (upperAt (v ∘ τ) j).2 _ * _ =
    _ * B _ (upperAt v j).2 * valAt _ (upperAt v j).2 _ * _
  rw [factor,factor,h₁,h₂,h₃,h₃,Function.comp_apply,hg]
  ring

/-! ## The simultaneous exchange of three disjoint pairs of slots -/

def weave (i j k : Fin q) : Perm (Pos q) :=
  swap (.inl i) (.inl k) * swap (.inr i) (.inr j) * swap (.inl j) (.inr k)

structure Distinct (i j k : Fin q) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

theorem Distinct.sign (d : Distinct i j k) : ε (weave i j k) = -1 := by
  rw [weave,ε_mul,ε_mul,ε_swap (by simpa using d.ik),ε_swap (by simpa using d.ij),
    ε_swap (by simp)]
  norm_num

namespace Distinct

theorem L (d : Distinct i j k) (r : Fin q) :
    weave i j k (.inl r) = if r = j then .inr k else .inl (swap i k r) := by
  have hij := d.ij
  have hik := d.ik
  have hjk := d.jk
  by_cases hj : r = j
  · subst r
    simp [weave,swap_apply_def,hik.symm,hjk.symm]
  by_cases hi : r = i
  · subst r; simp [weave,swap_apply_def,hj]
  by_cases hk : r = k
  · subst r; simp [weave,swap_apply_def,hj]
  simp [weave,swap_apply_def,hi,hj,hk]

theorem R (d : Distinct i j k) (r : Fin q) :
    weave i j k (.inr r) = if r = k then .inl j else .inr (swap i j r) := by
  have hij := d.ij
  have hjk := d.jk
  by_cases hk : r = k
  · subst r; simp [weave,swap_apply_def,hij.symm,hjk]
  by_cases hi : r = i
  · subst r; simp [weave,swap_apply_def,hk]
  by_cases hj : r = j
  · subst r; simp [weave,swap_apply_def,hk]
  simp [weave,swap_apply_def,hi,hj,hk]

theorem invol (d : Distinct i j k) : weave i j k * weave i j k = 1 := by
  ext x
  cases x with
  | inl r =>
    by_cases hj : r = j
    · subst r; simp [d.L,d.R]
    by_cases hi : r = i
    · subst r; simp [d.L,d.ij,d.jk.symm]
    by_cases hk : r = k
    · subst r; simp [d.L,d.ij,d.jk.symm]
    simp [d.L,hj,swap_apply_of_ne_of_ne hi hk]
  | inr r =>
    by_cases hk : r = k
    · subst r; simp [d.R,d.L]
    by_cases hi : r = i
    · subst r; simp [d.R,d.ik,d.jk]
    by_cases hj : r = j
    · subst r; simp [d.R,d.ik,d.jk]
    simp [d.R,hk,swap_apply_of_ne_of_ne hi hj]

theorem weave_left (d : Distinct i j k) (h₀ : (upperAt s j).1 = (lowerAt s k).1) :
    left (s ∘ weave i j k) = left s := by
  rw [left,left,← enum_comp (swap i k) (fun r ↦ (upperAt s r).1)]
  apply congrArg enum
  funext r
  simp only [upperAt,Function.comp_apply,d.L]
  by_cases h : r = j
  · subst r
    rw [if_pos rfl,swap_apply_of_ne_of_ne d.ij.symm d.jk]
    exact h₀.symm
  rw [if_neg h]

theorem same (d : Distinct i j k) (r : Fin q) (hi : r ≠ i) (hj : r ≠ j) (hk : r ≠ k) :
    upperAt (s ∘ weave i j k) r = upperAt s r ∧ lowerAt (s ∘ weave i j k) r = lowerAt s r := by
  simp [upperAt,lowerAt,d.L,d.R,hj,hk,swap_apply_of_ne_of_ne hi hk,swap_apply_of_ne_of_ne hi hj]

end Distinct

end Upq.Aq.Pf

end
