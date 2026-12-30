import Upq.Aq.Balance

/-! # Maximal minors with a consecutive set of rows

The rows decrease by one at each step. The column tuple is sorted
in increasing order for the term of least cost. -/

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

def line (z : ℤ) (i : Fin n) := z - i.val

def diagonalRows (z : ℤ) (x : Fin n → ℤ) : Rows := enum fun i ↦ pair (line z i) (x i)

def top (z : ℤ) (x : Fin n → ℤ) (M : Rows) := M + diagonalRows z x

def minor (z : ℤ) (x : Fin n → ℤ) (M : Rows) (F : Rows → ℂ) : ℂ :=
  ∑ σ : Perm (Fin n), ε σ * F (top z (x ∘ σ) M)

theorem cost_pair (x y : ℤ) : (pair x y).u * (pair x y).v = x * y := by
  rcases le_total x y with h|h <;> simp [pair,h,mul_comm]

theorem cost_top (z : ℤ) (x : Fin n → ℤ) (M : Rows) :
    cost (top z x M) = cost M + ∑ i, line z i * x i := by
  rw [top,cost_add]
  apply congrArg
  unfold diagonalRows cost enum
  rw [Multiset.map_map]
  exact sum_congr rfl (fun _ _ ↦ cost_pair _ _)

theorem line_anti (z : ℤ) : StrictAnti (line (n := n) z) := by
  intro i j h
  unfold line; omega

theorem line_opp (h : StrictMono x) : Antivary (line z) x :=
  fun _ _ he ↦ (line_anti _ (h.lt_iff_lt.mp he)).le

theorem rearrange [Fintype α] {f g : α → ℤ} (h : Antivary f g)
    (hg : Injective g) (σ : Perm α)
    (he : ∑ i, f i * g (σ i) ≤ ∑ i, f i * g i) : ∀ i, f (σ i) = f i := by
  have ha := h.sum_mul_eq_sum_mul_comp_perm_iff.mp
    (le_antisymm he h.sum_mul_le_sum_mul_comp_perm)
  have hle (i) : f i ≤ f (σ i) := by
    by_contra! hn
    let b := f i
    have hl (j) (_ : j ∈ univ) : step b (f (σ j)) ≤ step b (f j) := by
      unfold step b
      split_ifs with h₁ h₂
      · exact le_rfl
      · have hf := ha.symm (lt_of_not_ge h₂)
        dsimp at hf
        have hlt := lt_of_le_of_ne hf (by
          intro e
          have hji := σ.injective (hg e)
          exact h₂ (by rw [hji]))
        have := h hlt
        omega
      all_goals omega
    have hh := (sum_eq_sum_iff_of_le hl).mp (Equiv.sum_comp σ (step b ∘ f)) i (mem_univ _)
    simp [step,b,not_le.mpr hn] at hh
  intro i
  exact ((sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp (Equiv.sum_comp σ f).symm i (mem_univ _)).symm

theorem cost_min (h : StrictMono x) (σ : Perm (Fin n)) :
    cost (top z x M) ≤ cost (top z (x ∘ σ) M) := by
  rw [cost_top,cost_top]
  exact add_le_add_right ((line_opp h).sum_mul_le_sum_mul_comp_perm (σ := σ)) _

theorem cost_strict (h : StrictMono x) {σ : Perm (Fin n)} (hne : σ ≠ 1) :
    cost (top z x M) < cost (top z (x ∘ σ) M) := by
  by_contra! he
  rw [cost_top,cost_top] at he
  have hh := rearrange (line_opp h) h.injective σ (le_of_add_le_add_left he)
  exact hne (Perm.ext (fun i ↦ (line_anti z).injective (hh i)))

structure Gap (x : Fin n → ℤ) (i : Fin n) (w : ℤ) : Prop where
  sorted : StrictMono x
  lower : ∀ j, j < i → x j < w
  upper : w < x i

theorem Gap.fresh (h : Gap x i w) (j : Fin n) : w ≠ x j := by
  rcases lt_or_ge j i with hj|hj
  · exact (h.lower j hj).ne'
  exact (h.upper.trans_le (h.sorted.monotone hj)).ne

theorem Gap.update (h : Gap x i w) : StrictMono (Function.update x i w) := by
  intro j k hj
  simp only [Function.update_apply]
  split_ifs with hj' hk'
  · omega
  · subst j; exact h.upper.trans (h.sorted hj)
  · subst k; exact h.lower _ hj
  exact h.sorted hj

/-! ## Rearrangement with one row repeated -/

def extra (w : ℤ) (x : Fin n → ℤ) : Option (Fin n) → ℤ
  | none => w
  | some j => x j

def repeated (z : ℤ) (i : Fin n) := extra (line z i) (line (n := n) z)

theorem Gap.injective (h : Gap x i w) : Injective (extra w x) := by
  rintro (a|a) (b|b) he
  · rfl
  · exact (h.fresh b he).elim
  · exact (h.fresh a he.symm).elim
  exact congrArg some (h.sorted.injective he)

theorem Gap.opp (h : Gap x i w) : Antivary (repeated z i) (extra w x) := by
  rintro (a|a) (b|b) he
  · exact le_rfl
  · change w < x b at he
    exact (line_anti z).antitone (le_of_not_gt (fun hh ↦ (h.lower _ hh).not_gt he))
  · change x a < w at he
    exact (line_anti z (h.sorted.lt_iff_lt.mp (he.trans h.upper))).le
  exact line_opp h.sorted (i := a) (j := b) he

def insertPerm (j : Fin n) (σ : Perm (Fin n)) : Perm (Option (Fin n)) :=
  swap none (some j) * optionCongr σ

theorem ins_none (j : Fin n) (σ : Perm (Fin n)) : insertPerm j σ none = some j :=
  swap_apply_left none (some j)

theorem ins_some (x : Fin n → ℤ) (w : ℤ) (j : Fin n) (σ : Perm (Fin n)) (r : Fin n) :
    extra w x (insertPerm j σ (some r)) = update x j w (σ r) := by
  change extra _ _ (swap none (some j) (some (σ r))) = _
  by_cases h : σ r = j
  · rw [h,swap_apply_right,update_self]; rfl
  rw [swap_apply_of_ne_of_ne (by simp) (by simpa),update_of_ne h]
  rfl

theorem Gap.off_cost (h : Gap x i w) (hj : j ≠ i) (σ : Perm (Fin n)) :
    cost (top z x (pair (line z i) w ::ₘ M)) <
      cost (top z (Function.update x j w ∘ σ) (pair (line z i) (x j) ::ₘ M)) := by
  by_contra! he
  rw [cost_top,cost_top,cost_cons,cost_cons,cost_pair,cost_pair] at he
  have hle : ∑ r, repeated z i r * extra w x (insertPerm j σ r) ≤
      ∑ r, repeated z i r * extra w x r := by
    rw [Fintype.sum_option,Fintype.sum_option,ins_none]
    simp only [ins_some]
    simp only [repeated,extra,Function.comp_apply] at he ⊢
    omega
  have hh := rearrange h.opp h.injective _ hle none
  rw [ins_none] at hh
  exact hj ((line_anti z).injective hh)

theorem Gap.up_inj (h : Gap x i w) (j : Fin n) : Injective (Function.update x j w) := by
  intro a b he
  simp only [Function.update_apply] at he
  split_ifs at he with ha hb
  · exact ha.trans hb.symm
  · exact (h.fresh b he).elim
  · exact (h.fresh a he.symm).elim
  exact h.sorted.injective he

/-! ## Expansion at a duplicate row, tested against any linear functional -/

theorem enum_erase [Fintype α] [DecidableEq α] (f : α → β) (i : α) :
    enum f = f i ::ₘ ((univ.erase i).val.map f) := by
  rw [erase_val,← Multiset.map_cons,Multiset.cons_erase (by simp)]
  rfl

theorem exchange_at (h : ∀ r, r ≠ i → x r = y r) (z : ℤ) (M : Rows) :
    top z x (pair (line z i) (y i) ::ₘ M) = top z y (pair (line z i) (x i) ::ₘ M) := by
  rw [top,top,diagonalRows,diagonalRows,enum_erase _ i,
    enum_erase (fun r ↦ pair (line z r) (y r)) i,
    Multiset.cons_add,Multiset.cons_add,Multiset.add_cons,Multiset.add_cons,Multiset.cons_swap]
  congr 3
  apply Multiset.map_congr rfl
  intro j hj
  rw [h j (mem_erase.mp (show j ∈ univ.erase i from hj)).1]

theorem update_at (z w : ℤ) (x : Fin n → ℤ) (i : Fin n) (M : Rows) :
    top z (update x i w) (pair (line z i) (x i) ::ₘ M) =
      top z x (pair (line z i) w ::ₘ M) := by
  have he := exchange_at (x := update x i w) (y := x) (i := i)
    (fun _ hr ↦ update_of_ne hr _ _) z M
  rwa [update_self] at he

theorem off_swap (z w : ℤ) (x : Fin n → ℤ) (h : j ≠ i) (M : Rows) :
    top z (update (x ∘ swap i j) j w) (pair (line z i) ((x ∘ swap i j) j) ::ₘ M) =
    top z (update x j w) (pair (line z i) (x j) ::ₘ M) := by
  have he := exchange_at (x := update (x ∘ swap i j) j w) (y := update x j w) (i := i)
    (by
      intro r hr
      by_cases hr' : r = j
      · subst r; simp
      rw [update_of_ne hr',update_of_ne hr',comp_apply,swap_apply_of_ne_of_ne hr hr']) z M
  simpa only [update_of_ne h.symm,comp_apply,swap_apply_left,swap_apply_right] using he

theorem laplace (z w : ℤ) (x : Fin n → ℤ) (i : Fin n) (M : Rows) (F : Rows → ℂ) :
    minor z x (pair (line z i) w ::ₘ M) F =
      ∑ j, minor z (update x j w) (pair (line z i) (x j) ::ₘ M) F := by
  let P (r : Fin n) (σ : Perm (Fin n)) :=
    F (top z (update (x ∘ σ) r w) (pair (line z i) (x (σ r)) ::ₘ M))
  calc
    _ = ∑ r, ∑ σ : Perm (Fin n), ε σ * P r σ := by
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · exact sum_congr rfl fun σ _ ↦ congrArg (fun S ↦ ε σ * F S) (update_at z w (x ∘ σ) i M).symm
      intro j _ hj
      exact odd_sum (swap i j) (P j) (ε_swap hj.symm) fun σ ↦
        congrArg F (off_swap z w (x ∘ σ) hj M)
    _ = _ := by
      unfold minor
      rw [sum_comm,sum_comm (f := fun j σ ↦ ε σ *
        F (top z (update x j w ∘ σ) (pair (line z i) (x j) ::ₘ M)))]
      apply sum_congr rfl
      intro σ _
      apply Fintype.sum_equiv σ
      intro j
      rw [update_comp_eq_of_injective _ σ.injective]

end Upq.Aq.Pf

end
