import Upq.Aq.Laplace

/-! # Symmetry of the variables and the first differing index -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}
open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}
variable {x y : Fin n → ℤ} {i j k : Fin n} {z w : ℤ} {M N : Rows} {F : Rows → ℂ}
open Function

theorem mono_span (h : StrictMono x) (hij : i ≤ j) : x i + j.val ≤ x j + i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction j using Fin.induction with
    | zero =>
      have he : i = 0 := le_antisymm hij (Fin.zero_le _)
      subst i
      exact le_rfl
    | succ j ih =>
      by_cases he : i = j.succ
      · subst i; exact le_rfl
      have he₁ : j.succ.val = j.castSucc.val + 1 := rfl
      have := ih (by omega)
      have := h (show j.castSucc < j.succ by omega)
      omega

theorem later_excluded (h : Gap x i w) (z : ℤ) (hij : i ≤ j) :
    pair (line z j) (x j) ≠ pair (line z i) w := by
  intro he
  have he' : line z j = line z i ∧ x j = w ∨ line z j = w ∧ x j = line z i := by
    have h₁ := congrArg Angular.Row.u he
    have h₂ := congrArg Angular.Row.v he
    simp only [pair] at h₁ h₂
    omega
  have := mono_span h.sorted hij
  have hl := h.upper
  unfold line at he'
  omega

structure Earlier (y x : Fin n → ℤ) (i : Fin n) : Prop where
  here : y i < x i
  before : ∀ j, j < i → y j = x j

theorem earlier_of_ne (h : x ≠ y) : ∃ i, Earlier x y i ∨ Earlier y x i := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp h
  let S := univ.filter fun i ↦ x i ≠ y i
  have he : S.Nonempty := ⟨r,by simp [S,hr]⟩
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image id he
  have h₁ (j) (hj : j < i) : x j = y j :=
    by_contra fun hn ↦ hj.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _,hn⟩))
  rcases lt_or_gt_of_ne (mem_filter.mp hi).2 with h|h
  · exact ⟨i,Or.inl ⟨h,h₁⟩⟩
  exact ⟨i,Or.inr ⟨h,fun _ hj ↦ (h₁ _ hj).symm⟩⟩

theorem Earlier.gap (he : Earlier y x i) (hy : StrictMono y) (hx : StrictMono x) :
    Gap x i (y i) :=
  ⟨hx,fun j hj ↦ (he.before j hj).symm.trans_lt (hy hj),he.here⟩

theorem Earlier.count (he : Earlier y x i) (hy : StrictMono y) (hx : StrictMono x) (z : ℤ) :
    (diagonalRows z x).count (pair (line z i) (y i)) <
      (diagonalRows z y).count (pair (line z i) (y i)) := by
  simp only [diagonalRows,enum_count,Fintype.card_subtype]
  apply card_lt_card
  have hgap := he.gap hy hx
  constructor
  · intro j hj
    have h := (mem_filter.mp hj).2
    have hij := lt_of_not_ge fun hg ↦ later_excluded hgap z hg h
    exact mem_filter.mpr ⟨mem_univ _,by rw [he.before j hij]; exact h⟩
  intro hh
  have him := hh (x := i) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  exact later_excluded hgap z le_rfl (mem_filter.mp him).2

theorem Earlier.divide (he : Earlier y x i) (hy : StrictMono y) (hx : StrictMono x)
    (ht : top z x M = top z y N) : pair (line z i) (y i) ∈ M := by
  have hh := congrArg (Multiset.count (pair (line z i) (y i))) ht
  rw [top,top,Multiset.count_add,Multiset.count_add] at hh
  have := he.count hy hx z
  exact Multiset.count_pos.mp (by omega)

/-! ## A unique preferred divisor and descent among divisors -/

def indexSum (S : Rows) (x : Fin n → ℤ) :=
  ∑ i, ((endpoints S).toFinset.filter fun t ↦ t ≤ x i).card

theorem value_mem (z : ℤ) (x : Fin n → ℤ) (M : Rows) (i : Fin n) :
    x i ∈ endpoints (top z x M) := by
  have hm : pair (line z i) (x i) ∈ top z x M :=
    Multiset.mem_add.mpr (Or.inr (mem_enum.mpr ⟨i,rfl⟩))
  rw [endpoints,Multiset.mem_add]
  rcases le_total (x i) (line z i) with h|h
  · exact .inr (Multiset.mem_map.mpr ⟨_,hm,by simp [pair,h]⟩)
  exact .inl (Multiset.mem_map.mpr ⟨_,hm,by simp [pair,h]⟩)

theorem Gap.descends (h : Gap x i w) (M : Rows) (z : ℤ) :
    indexSum (top z x M) (Function.update x i w) < indexSum (top z x M) x := by
  let E := (endpoints (top z x M)).toFinset
  have hs : E.filter (· ≤ w) ⊂ E.filter (· ≤ x i) := by
    constructor
    · intro r hr
      exact mem_filter.mpr ((mem_filter.mp hr).imp_right fun hh ↦ hh.trans h.upper.le)
    intro he
    have hm : x i ∈ E.filter (· ≤ x i) :=
      mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (value_mem _ _ _ _),le_rfl⟩
    exact h.upper.not_ge (mem_filter.mp (he hm)).2
  unfold indexSum
  apply sum_lt_sum
  · intro j _
    by_cases he : j = i
    · subst j; rw [update_self]; exact (card_lt_card hs).le
    rw [update_of_ne he]
  exact ⟨i,mem_univ _,by rw [update_self]; exact card_lt_card hs⟩

structure Preferred (z : ℤ) (x : Fin n → ℤ) (M : Rows) : Prop where
  sorted : StrictMono x
  reduced : ∀ i w, Gap x i w → pair (line z i) w ∉ M

theorem Preferred.unique (h : Preferred z x M) (g : Preferred z y N)
    (he : top z x M = top z y N) : x = y ∧ M = N := by
  by_cases hxy : x = y
  · subst y
    exact ⟨rfl,add_right_cancel he⟩
  obtain ⟨i,h₀|h₀⟩ := earlier_of_ne hxy
  · exact (g.reduced _ _ (h₀.gap h.sorted g.sorted) (h₀.divide h.sorted g.sorted he.symm)).elim
  exact (h.reduced _ _ (h₀.gap g.sorted h.sorted) (h₀.divide g.sorted h.sorted he)).elim

/-- The induction step needed at each fixed cost. -/
theorem straighten (z : ℤ) (n : ℕ) (F : Rows → ℂ) (t : ℤ)
    (h₀ : ∀ (x : Fin n → ℤ) (M), Injective x →
      t < cost (top z x M) → (∀ σ : Perm (Fin n), t < cost (top z (x ∘ σ) M)) →
      minor z x M F = 0)
    (h₁ : ∀ (x : Fin n → ℤ) (M), Preferred z x M →
      cost (top z x M) = t → minor z x M F = 0)
    (x : Fin n → ℤ) (M : Rows) (hx : StrictMono x)
    (hc : cost (top z x M) = t) : minor z x M F = 0 := by
  generalize he : indexSum (top z x M) x = d
  induction d using Nat.strong_induction_on generalizing x M with
  | h d ih =>
    by_cases h : Preferred z x M
    · exact h₁ x M h hc
    have hn : ¬∀ i w, Gap x i w → pair (line z i) w ∉ M := fun h' ↦ h ⟨hx,h'⟩
    push Not at hn
    obtain ⟨i,w,hg,hm⟩ := hn
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [laplace z w x i M F,sum_eq_single_of_mem i (mem_univ _)]
    · refine ih _ ?_ _ _ hg.update (by rw [update_at,hc]) rfl
      rw [update_at,← he]
      exact hg.descends _ _
    intro j _ hj
    have hh (σ : Perm (Fin n)) := hc.symm.trans_lt (hg.off_cost hj σ)
    exact h₀ _ _ (hg.up_inj j) (hh 1) hh

/-! ## Ordering the column indices in a determinant -/

theorem minor_comp (z : ℤ) (x : Fin n → ℤ) (M : Rows) (F : Rows → ℂ) (τ : Perm (Fin n)) :
    minor z (x ∘ τ) M F = ε τ * minor z x M F := by
  unfold minor
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ),mul_sum]
  apply sum_congr rfl
  intro σ _
  change _ = ε τ * (ε (τ*σ) * F (top z ((x ∘ τ) ∘ σ) M))
  rw [ε_mul,← mul_assoc,← mul_assoc,ε_sq,one_mul]

theorem minor_repeat (hx : ¬Injective x) (z : ℤ) (M : Rows) (F : Rows → ℂ) :
    minor z x M F = 0 := by
  unfold Injective at hx
  push Not at hx
  obtain ⟨i,j,he,hn⟩ := hx
  have hc : x ∘ swap i j = x := by
    funext r
    by_cases hi : r = i
    · subst r; simpa using he.symm
    by_cases hj : r = j
    · subst r; simpa using he
    simp [swap_apply_of_ne_of_ne hi hj]
  have hh := minor_comp z x M F (swap i j)
  rw [hc,ε_swap hn,neg_one_mul] at hh
  exact neg_eq_self.mp hh.symm

theorem sort_inj (hx : Injective x) : ∃ σ : Perm (Fin n), StrictMono (x ∘ σ) := by
  exact ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective
    (hx.comp (Tuple.sort x).injective)⟩

def Vanish (z : ℤ) (n : ℕ) (F : Rows → ℂ) (t : ℤ) :=
  ∀ (x : Fin n → ℤ) (M), StrictMono x → t ≤ cost (top z x M) → minor z x M F = 0

theorem Vanish.all (h : Vanish z n F t) (x : Fin n → ℤ) (M)
    (hc : ∀ σ : Perm (Fin n), t ≤ cost (top z (x ∘ σ) M)) : minor z x M F = 0 := by
  by_cases hx : Injective x
  · obtain ⟨σ,hσ⟩ := sort_inj hx
    have he := h _ _ hσ (hc _)
    rw [minor_comp] at he
    exact (mul_eq_zero.mp he).resolve_left (ε_ne _)
  exact minor_repeat hx _ _ _

theorem Vanish.congr (h : Vanish z n F t) {G : Rows → ℂ}
    (he : ∀ M, t ≤ cost M → F M = G M) : Vanish z n G t := by
  intro x M hx hc
  rw [← h x M hx hc,minor,minor]
  exact sum_congr rfl fun σ _ ↦ congrArg (ε σ * ·) (he _ (hc.trans (cost_min hx σ))).symm

theorem vanishing_step (h : Vanish z n F (t+1))
    (hp : ∀ (x : Fin n → ℤ) (M), Preferred z x M →
      cost (top z x M) = t → minor z x M F = 0) : Vanish z n F t := by
  intro x M hx hc
  rcases hc.eq_or_lt with he|he
  · exact straighten z n F t (fun x M _ _ hh ↦ h.all x M (fun σ ↦ by have := hh σ; omega))
      hp x M hx he.symm
  exact h _ _ hx (by omega)

/-! ## Separation of a monomial which is not divisible by an antidiagonal

At a fixed cost impose the relation given by the preferred divisor.
Expansion at a repeated row then gives every other relation of that cost. -/

def rest (z : ℤ) (x : Fin n → ℤ) (M : Rows) (F : Rows → ℂ) :=
  ∑ σ ∈ univ.erase (1 : Perm (Fin n)), ε σ * F (top z (x ∘ σ) M)

theorem minor_head (z : ℤ) (x : Fin n → ℤ) (M : Rows) (F : Rows → ℂ) :
    minor z x M F = rest z x M F + F (top z x M) := by
  rw [minor,← sum_erase_add _ _ (mem_univ (1 : Perm (Fin n))),ε_one,one_mul]
  rfl

theorem choose_relation (z : ℤ) (n : ℕ) (F : Rows → ℂ) (S : Rows) :
    ∃ a : ℂ, ∀ (x : Fin n → ℤ) (M), Preferred z x M → top z x M = S → a = -rest z x M F := by
  by_cases he : ∃ (x : Fin n → ℤ) (M : Rows), Preferred z x M ∧ top z x M = S
  · obtain ⟨x,M,h,rfl⟩ := he
    refine ⟨-rest z x M F,?_⟩
    intro y N hy ht
    obtain ⟨rfl,rfl⟩ := hy.unique h ht
    rfl
  exact ⟨0,fun x M hx he' ↦ (he ⟨x,M,hx,he'⟩).elim⟩

theorem Vanish.extend (h : Vanish z n F (t+1)) :
    ∃ G, Vanish z n G t ∧ ∀ M, t < cost M → G M = F M := by
  choose f hf using choose_relation z n F
  let G := fun S ↦ if cost S = t then f S else F S
  have hg (M) (hc : t < cost M) : G M = F M := if_neg hc.ne'
  have h₀ := h.congr (G := G) (fun M hc ↦ (hg _ (by omega)).symm)
  refine ⟨G,vanishing_step h₀ ?_,hg⟩
  intro x M hx hc
  have hr : rest z x M G = rest z x M F := by
    apply sum_congr rfl
    intro σ hσ
    rw [hg _ (hc.symm.trans_lt (cost_strict hx.sorted (mem_erase.mp hσ).1))]
  rw [minor_head,hr,show G (top z x M) = f _ from if_pos hc,hf _ x M hx rfl,add_neg_cancel]

def Divisible (z : ℤ) (n : ℕ) (D : Rows) :=
  ∃ (x : Fin n → ℤ) (M : Rows), StrictMono x ∧ top z x M = D

theorem initial_vanishing (h : ¬Divisible z n D) : Vanish z n (delta D) (cost D) := by
  intro x M hx hc
  apply sum_eq_zero
  intro σ _
  have hn : top z (x ∘ σ) M ≠ D := by
    intro he
    by_cases hσ : σ = 1
    · subst σ
      exact h ⟨x,M,hx,he⟩
    exact (hc.trans_lt (cost_strict hx hσ)).ne (congrArg cost he.symm)
  rw [delta,if_neg hn,mul_zero]

theorem separate (h : ¬Divisible z n D) (d : ℕ) :
    ∃ F, Vanish z n F (cost D - d) ∧ (∀ S, cost D ≤ cost S → F S = delta D S) := by
  induction d with
  | zero => exact ⟨_,by simpa using initial_vanishing h,fun _ _ ↦ rfl⟩
  | succ d ih =>
    obtain ⟨F,hF,hf⟩ := ih
    have he : cost D - (d.succ:ℤ) + 1 = cost D - d := by omega
    rw [← he] at hF
    obtain ⟨G,hG,hg⟩ := hF.extend
    exact ⟨G,hG,fun S hs ↦ (hg S (by omega)).trans (hf S hs)⟩

theorem Least.separate (h : Least I D) (hs : Layout I s) (hn : ¬Divisible z n D) (d : ℕ) :
    ∃ F, Vanish z n F (cost D - d) ∧ moment (opens 0 I) s F ≠ 0 := by
  obtain ⟨F,hF,hf⟩ := Pf.separate hn d
  refine ⟨F,hF,?_⟩
  suffices moment (opens 0 I) s F = coeff (opens 0 I) s D by
    rw [this]; exact hs.support.mp h.supp
  rw [coeff,moment_sum,moment_sum]
  apply sum_congr rfl
  intro S _
  by_cases he : coeff (opens 0 I) s S = 0
  · rw [he,zero_mul,zero_mul]
  by_cases hd : D = S
  · rw [hf S (hd ▸ le_rfl)]
  rw [hf S (h.cost_lt (hs.support.mpr he) hd).le]

end Upq.Aq.Pf

end
