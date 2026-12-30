import Upq.ExtremeConfiguration
import Upq.Chain

/-! # Section 18. The mixed form after a change of endpoints

The hypotheses in this file are the individual implications used from
Sections 15–17. They must be supplied for the opposition form. -/

namespace Upq.Angular.SignPredicates
open Multiset
variable (S : SignPredicates)

/-- Proposition 15.6, positivity of the shifted list. -/
def ShiftPositive : Prop :=
  ∀ {D D' a r}, S.Positive D → S.P D a → Chain D a D' r → S.Positive D'

/-- Lemma 15.3 in the case where all rows are used. -/
def Exhausted : Prop :=
  ∀ {D D' a}, S.Positive D → S.P D a → Chain D a D' 0 → ∀ w, S.Mixed D a w 1

/-- Equation (100). When r is zero the mixed form means the dual
polynomial on the original list, up to the positive factor (h+1)/h. -/
def ShiftDual : Prop :=
  ∀ {D D' a w r}, S.Positive D → S.P D a → S.Q D (1-w) → Chain D a D' r →
    (r : ℤ) < D.card + a - w → (S.Q D' (1-w) ↔ S.Mixed D a w r)

/-- Exterior contraction in the proof of Corollary 16.3. -/
def ExteriorBound : Prop :=
  ∀ {D D' t w r}, S.Positive D → S.P D t → S.Q D (1-w) → Chain D t D' r →
    w < t → S.Mixed D t w r

/-- Proposition 16.2. -/
def PartialTrace : Prop :=
  ∀ {D D' a w r}, S.Positive D → S.P D a → S.Q D (1-w) → Chain D a D' r →
    1 ≤ r → (r : ℤ) < D.card + a - w → S.Mixed D a w r → S.Mixed D a w 1

/-- Lemma 17.1. -/
def Reinsert : Prop :=
  ∀ {D : Rows} {a b w : ℤ} {g : ℕ}, 1 ≤ g →
    0 ≤ (b+1-a-w)*(a+g+1-w) → S.Positive D → S.Positive (portion (b+1) (a+1) g + D) →
    S.Q D (1-w) → S.Q (portion (b+1) (a+1) g + D) (1-w)

variable {S : SignPredicates}

/-- Corollary 16.3. -/
theorem shift_right (shift : S.ShiftPositive) (change : S.ShiftDual)
    (ext : S.ExteriorBound) {R R' : Rows} {t w : ℤ} {r : ℕ}
    (h : S.Remaining R t w) (chain : Chain R t R' r) (hw : w < t) :
    S.Positive R' ∧ S.Q R' (1-w) := by
  have hr : (r : ℤ) < R.card + t - w := by have := chain.bounds.1; omega
  exact ⟨shift h.positive h.left chain, (change h.positive h.left h.right chain hr).mpr
    (ext h.positive h.left h.right chain hw)⟩

theorem mixed_contradiction (shift : S.ShiftPositive) (exhausted : S.Exhausted)
    (change : S.ShiftDual) (ext : S.ExteriorBound) (trace : S.PartialTrace)
    (reinsert : S.Reinsert) {m g : ℕ} {D R : Rows} {y : Row} {a b : ℤ}
    (h : S.Obstruction m D y a b) (sel : Selection D a b g R)
    (hr : S.Remaining R (a+g) y.u) : False := by
  obtain ⟨hg,hw,_,_,hsign⟩ := h.bounds sel
  obtain ⟨R',r,chain⟩ := chain_exists R (a+g)
  obtain ⟨hp,hq⟩ := shift_right shift change ext hr chain hw
  have hb : AtMost b R := (atMost_add.mp (sel.decomp ▸ h.first)).2
  have hchain : Chain D a (portion (b+1) (a+1) g + R') r := by
    rw [sel.decomp]
    exact chain.prepend hb
  have hlt : (r : ℤ) < D.card + a - y.u := by
    rw [sel.decomp,card_add,portion_card]
    have := chain.bounds.1
    omega
  apply h.failure
  by_cases hzero : r = 0
  · subst r
    exact exhausted h.positive h.left hchain _
  have hnew := shift h.positive h.left hchain
  have hright := reinsert hg hsign hp hnew hq
  exact trace h.positive h.left h.right hchain (by omega) hlt
    ((change h.positive h.left h.right hchain hlt).mp hright)

end Upq.Angular.SignPredicates
