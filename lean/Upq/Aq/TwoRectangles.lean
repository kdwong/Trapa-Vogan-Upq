import Upq.Aq.TwoValues
import Upq.Aq.CompactEuler

/-! # Shifted compact alternation in two adjacent blocks -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {L : Multiset ℤ} {A : Order q}

namespace Two
variable {c d : Column} {n m i j : ℕ}

def Decreases (n : ℕ) (x : Sequence) : Prop :=
  ∀ i j : ℕ, i < j → j < n → x j ≤ x i

def Regular (n : ℕ) (x : Sequence) : Prop :=
  ∀ i j : ℕ, i < j → j < n → x i - i ≠ x j - j

def Hits (n : ℕ) (x : Sequence) (γ : Angular.Weight n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, x i.val - i.val = γ (σ i) - (σ i).val

theorem Hits.regular {x : Sequence} {γ : Angular.Weight n} (h : Hits n x γ)
    (hγ : Antitone γ) : Regular n x := by
  obtain ⟨σ,hσ⟩ := h
  intro i j hij hj e
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨j,hj⟩
  have he : γ (σ a) - (σ a).val = γ (σ b) - (σ b).val :=
    (hσ a).symm.trans (e.trans (hσ b))
  have hn : σ a ≠ σ b := σ.injective.ne (show a ≠ b by simp [a,b,hij.ne])
  rcases hn.lt_or_gt with hh|hh
  · have := hγ hh.le
    omega
  · have := hγ hh.le
    omega

theorem Hits.dominant {x : Sequence} {γ : Angular.Weight n} (h : Hits n x γ)
    (hγ : Antitone γ) (hx : Decreases n x) : ∀ i, x i.val = γ i := by
  obtain ⟨σ,hσ⟩ := h
  have hσ' : StrictMono σ := by
    intro i j hij
    by_contra! hh
    have := hγ hh
    have := hx i.val j.val hij j.isLt
    have := hσ i
    have := hσ j
    omega
  rw [hσ'.eq_id] at hσ
  intro i
  exact sub_left_inj.mp (hσ i)

def rect (n m : ℕ) (a : ℤ) (h : 0 ≤ a) : Part n m where
  f i := if i < n ∧ i < m then a else 0
  nonneg := by intro; split <;> omega
  dec := by intro i j hij; dsimp only; split_ifs <;> omega
  pad := by intro i hi; split <;> omega

def row (a b : ℤ) (n m : ℕ) (k l : Sequence) : Sequence := fun i ↦
  if i < n then a + k i else b - l (n+m-1-i)

theorem row_left {k l : Sequence} (h : i < n) :
    row a b n m k l i = a + k i := if_pos h

theorem row_right {k l : Sequence} (h : n ≤ i) :
    row a b n m k l i = b - l (n+m-1-i) := if_neg h.not_gt

theorem row_decreases {k l : Sequence} (hk : Antitone k) (hl : Antitone l)
    (h : ∀ i < n, ∀ j < m, b - l j ≤ a + k i) : Decreases (n+m) (row a b n m k l) := by
  intro i j hij hj
  by_cases h₁ : j < n
  · rw [row_left h₁,row_left (hij.trans h₁)]
    exact add_le_add_right (hk hij.le) _
  by_cases h₂ : i < n
  · rw [row_right (by omega),row_left h₂]
    exact h i h₂ _ (by omega)
  rw [row_right (by omega),row_right (by omega)]
  exact sub_le_sub_left (hl (by omega)) _

theorem row_collision {r s u v : ℕ} (k : Part r v) (l : Part u s)
    (hr : v < r) (hu : s < u) (hg : 0 < b-a)
    (hd : b-a ≤ (r:ℤ)-v ∨ b-a ≤ (u:ℤ)-s) : ¬Regular (r+u) (row a b r u k.f l.f) := by
  intro h
  rcases hd with hd|hd
  · apply h (r-(b-a).toNat) r (by omega) (by omega)
    rw [row_left (by omega),row_right le_rfl,k.pad _ (.inr (by omega)),l.pad _ (.inr (by omega))]
    omega
  · apply h (r-1) (r-1+(b-a).toNat) (by omega) (by omega)
    rw [row_left (by omega),row_right (by omega),k.pad _ (.inr (by omega)),l.pad _ (.inr (by omega))]
    omega

section
/-! ## The terms that can contribute to the trivial upper row -/

variable {r s u v : ℕ}

theorem regular_dominant (k : Part r v) (l : Part u s)
    (hg : b ≤ a ∨ b-a ≤ (r:ℤ)-v ∨ b-a ≤ (u:ℤ)-s)
    (h : Regular (r+u) (row a b r u k.f l.f)) :
    Decreases (r+u) (row a b r u k.f l.f) := by
  apply row_decreases k.dec l.dec
  intro i hi j hj
  by_contra! he
  have hn := k.nonneg i
  have hm := l.nonneg j
  rcases hg with h₀|h₀|h₀
  · omega
  · have := l.dec (show j ≤ u-1 by omega)
    have := l.nonneg (u-1)
    let z := (b-a-l.f (u-1)).toNat
    apply h (r-z) r (by unfold z; omega) (by omega)
    rw [row_left (by unfold z; omega),row_right le_rfl,k.pad _ (.inr (by unfold z; omega)),
      show r+u-1-r = u-1 by omega]
    unfold z
    omega
  · have := k.dec (show i ≤ r-1 by omega)
    have := k.nonneg (r-1)
    let z := (b-a-k.f (r-1)).toNat
    apply h (r-1) (r-1+z) (by unfold z; omega) (by unfold z; omega)
    rw [row_left (by omega),row_right (by unfold z; omega),l.pad _ (.inr (by unfold z; omega))]
    unfold z
    omega

def U₁ (c d : Column) := c.low - d.r
def U₂ (c d : Column) := d.low - c.s
def V₁ (c d : Column) := c.low - d.s
def V₂ (c d : Column) := d.low - c.r

@[ext] structure Term (c d : Column) where
  k : Part c.r d.s
  l : Part d.r c.s

def Term.upper (t : Term c d) := row (U₁ c d) (U₂ c d) c.r d.r t.k.f t.l.f
def Term.lower (t : Term c d) := row (V₁ c d) (V₂ c d) c.s d.s t.l.f t.k.f

structure Aligned (c d : Column) : Prop where
  left : U₁ c d ≤ 0
  right : 0 ≤ U₂ c d
  lp : U₁ c d = 0 ∨ c.r ≤ d.s
  rp : U₂ c d = 0 ∨ d.r ≤ c.s
  gap : U₂ c d ≤ U₁ c d ∨ U₂ c d - U₁ c d ≤ (c.r:ℤ)-d.s ∨
    U₂ c d - U₁ c d ≤ (d.r:ℤ)-c.s

def special (h : Aligned c d) : Term c d :=
  ⟨rect _ _ (-(U₁ c d)) (neg_nonneg.mpr h.left),rect _ _ (U₂ c d) h.right⟩

theorem special_zero (h : Aligned c d) :
    ∀ i < c.r+d.r, (special h).upper i = 0 := by
  intro i hi
  have := h.lp
  have := h.rp
  unfold Term.upper row
  dsimp only [special,rect]
  split_ifs <;> omega

/-- The upper row determines the two partitions. -/
theorem Term.eq_of_upper {t s : Term c d}
    (he : ∀ i, i < c.r+d.r → t.upper i = s.upper i) : t = s := by
  apply Term.ext <;> refine Part.eq_of_values fun i ↦ ?_
  · have hx := he i.val (by omega)
    rw [Term.upper,Term.upper,row_left i.isLt,row_left i.isLt] at hx
    exact add_left_cancel hx
  have hx := he (c.r+d.r-1-i.val) (by omega)
  rw [Term.upper,Term.upper,row_right (by omega),row_right (by omega),
    show c.r+d.r-1-(c.r+d.r-1-i.val) = i.val by omega] at hx
  exact sub_right_inj.mp hx

theorem Term.unique (h : Aligned c d) (t : Term c d)
    (he : Hits (c.r+d.r) t.upper 0) :
    t.k.f = (special h).k.f ∧ t.l.f = (special h).l.f := by
  have h₀ : Antitone (0 : Angular.Weight (c.r+d.r)) := fun _ _ _ ↦ le_rfl
  have hz (i) (hi : i < c.r+d.r) : t.upper i = 0 :=
    he.dominant h₀ (regular_dominant t.k t.l h.gap (he.regular h₀)) ⟨i,hi⟩
  have ht : t = special h := Term.eq_of_upper fun i hi ↦ (hz i hi).trans (special_zero h i hi).symm
  rw [ht]
  exact ⟨rfl,rfl⟩

end

end Two

/-! ## The two Cauchy factors of the compact character formula -/

namespace Two
variable {c d : Column} {n m i j : ℕ}

structure Term.Matches (t : Term c d) (γ : Angular.Weight q) : Prop where
  up : Hits (c.r+d.r) t.upper 0
  down : Hits q t.lower γ

/-- Support and the case of positive terms only in the signed
Blattner formula. No assertion of dominance for a particular term is
included. The two partitions are padded independently. -/
structure Euler (G : UnitaryPair p q) (X : Representations.{0} G.pair) (c d : Column) : Prop where
  support : Nontrivial X.V → ∃ t : Term c d,
    Regular (c.r+d.r) t.upper ∧ Regular (c.s+d.s) t.lower
  upper : ∀ γ, ContainsLower G X γ → Antitone γ ∧ ∃ t : Term c d, t.Matches γ
  positive : ∀ γ, Antitone γ → (∃ t : Term c d, t.Matches γ) →
    (∀ t : Term c d, t.Matches γ → Decreases (c.r+d.r) t.upper ∧ Decreases q t.lower) →
    ContainsLower G X γ

end Two

namespace Two
variable {c d : Column}

theorem signature : Signature [c,d] p q ↔ c.r+d.r = p ∧ c.s+d.s = q := by
  simp [Signature,upper,lower]

theorem admissible : Admissible [c,d] ↔ d.low ≤ c.low ∨ d.high ≤ c.high := by
  simp [Admissible,Column.center,Column.high,abs_eq_max_neg]
  omega

theorem allowed (he : Euler G X c d) (hn : Nontrivial X.V)
    (ht : d.low ≤ c.low ∧ c.high ≤ d.high ∨ c.low ≤ d.low ∧ d.high ≤ c.high) :
    (c.r ≥ d.s ∧ c.s ≥ d.r) ∨ (d.r ≥ c.s ∧ d.s ≥ c.r) := by
  obtain ⟨t,hu,hv⟩ := he.support hn
  simp only [Column.high,Column.size,Nat.cast_add] at ht
  by_cases h : d.s < c.r ∧ c.s < d.r
  · exact False.elim (row_collision (a := U₁ c d) (b := U₂ c d) t.k t.l h.1 h.2
      (by unfold U₁ U₂; omega) (by unfold U₁ U₂; omega) hu)
  by_cases h' : d.r < c.s ∧ c.r < d.s
  · exact False.elim (row_collision (a := V₁ c d) (b := V₂ c d)
      ⟨t.l.f,t.l.nonneg,t.l.dec,fun i h ↦ t.l.pad i h.symm⟩
      ⟨t.k.f,t.k.nonneg,t.k.dec,fun i h ↦ t.k.pad i h.symm⟩ h'.1 h'.2
      (by unfold V₁ V₂; omega) (by unfold V₁ V₂; omega) hv)
  omega

def Fits (c d : Column) (a b : ℤ) : Prop :=
  ∃ h : Aligned c d, Decreases (c.s+d.s) (special h).lower ∧
    ∀ i < c.s+d.s, (special h).lower i = a ∨ (special h).lower i = b

theorem invariant (he : Euler G X c d) (hq : c.s+d.s = q) (hf : Fits c d a b) :
    Nontrivial (W G X).V ∧ TwoValues G X a b := by
  subst q
  obtain ⟨h,hd,hv⟩ := hf
  have eq (t : Term c d) {γ : Angular.Weight (c.s+d.s)} (ht : t.Matches γ) :
      t.lower = (special h).lower := by
    obtain ⟨h₁,h₂⟩ := t.unique h ht.up
    rw [Term.lower,Term.lower,h₁,h₂]
  constructor
  · let γ : Angular.Weight (c.s+d.s) := fun i ↦ (special h).lower i.val
    have hm : Antitone γ := by
      intro i j hij
      rcases hij.eq_or_lt with rfl|h'
      · exact le_rfl
      exact hd _ _ h' j.isLt
    apply ContainsLower.nontrivial (γ := γ)
    apply he.positive γ hm
    · exact ⟨special h,⟨1,fun i ↦ by simp [special_zero h i.val i.isLt]⟩,1,fun _ ↦ rfl⟩
    intro t ht
    rw [eq t ht]
    exact ⟨regular_dominant t.k t.l h.gap (ht.up.regular fun _ _ _ ↦ le_rfl),hd⟩
  · intro γ hγ i
    obtain ⟨hm,t,ht⟩ := he.upper _ hγ
    have hl := ht.down
    rw [eq t ht] at hl
    rw [← hl.dominant hm hd]
    exact hv _ i.isLt

end Two

end Upq.Aq

end
