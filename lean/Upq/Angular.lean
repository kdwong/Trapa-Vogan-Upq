import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.OrderedMonoid
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-! # Lists of pairs, Section 5

Both endpoint lattices have step one. Subtract a common origin ε from
all the endpoints and 2ε from the angular weights. In these coordinates
the pairs have integral entries. A list is a multiset, with repetitions.
Angular and radial orders will be used only where an order is required. -/

namespace Upq.Angular
open Multiset

structure Row where
  u : ℤ
  v : ℤ
  valid : v ≤ u
  deriving DecidableEq

abbrev Rows := Multiset Row

def Row.γ (x : Row) : ℤ := x.u + x.v
def Row.diameter (x : Row) : ℤ := x.u - x.v
def Row.dual (x : Row) : Row := ⟨-x.v,-x.u,neg_le_neg x.valid⟩
def dual (D : Rows) : Rows := D.map Row.dual

/-- Reorder the two entries of a signed inducing row. -/
def pair (a b : ℤ) : Row := ⟨max a b,min a b,min_le_max⟩

def AtMost (b : ℤ) (D : Rows) : Prop := ∀ y ∈ D, y.γ ≤ b
def Below (b : ℤ) (D : Rows) : Prop := ∀ y ∈ D, y.γ < b
def Uniform (b : ℤ) (D : Rows) : Prop := ∀ y ∈ D, y.γ = b
def Cut (L R : Rows) : Prop := ∀ x ∈ L, ∀ y ∈ R, y.γ < x.γ

/-- The row of largest radius in the first angular block. -/
def Leading (x : Row) (D : Rows) : Prop :=
  AtMost x.γ D ∧ ∀ y ∈ D, y.γ = x.γ → y.u ≤ x.u

/-- Among rows of maximal upper endpoint, choose one of largest angle. -/
def Extreme (x : Row) (D : Rows) : Prop :=
  (∀ y ∈ D, y.u ≤ x.u) ∧ ∀ y ∈ D, y.u = x.u → y.γ ≤ x.γ

def Strict (x : Row) (D : Rows) : Prop :=
  Below x.γ D ∧ ∀ y ∈ D, y.u < x.u

/-- Unordered endpoints with prescribed sum. -/
def slot (b a : ℤ) : Row := pair a (b-a)

/-- The first g rows of (66) with angular value b. -/
def portion (b a : ℤ) : ℕ → Rows
  | 0 => 0
  | g+1 => slot b a ::ₘ portion b (a+1) g

/-- At each step take a row with the required endpoint in the first
angular block, if one exists. Otherwise pass over that block. The new
list has one endpoint increased by one in each chosen row. The last
index r counts the unused rows. -/
inductive Chain : Rows → ℤ → Rows → ℕ → Prop
  | nil (a : ℤ) : Chain 0 a 0 0
  | take {D D' : Rows} {a b : ℤ} {r : ℕ} (h : AtMost b D) (tail : Chain D (a+1) D' r) :
      Chain (slot b a ::ₘ D) a (slot (b+1) (a+1) ::ₘ D') r
  | pass {D D' : Rows} {x : Row} {a : ℤ} {r : ℕ}
      (h : AtMost x.γ D) (hn : slot x.γ a ∉ x ::ₘ D) (tail : Chain D a D' r) :
      Chain (x ::ₘ D) a (x ::ₘ D') (r+1)

end Upq.Angular
