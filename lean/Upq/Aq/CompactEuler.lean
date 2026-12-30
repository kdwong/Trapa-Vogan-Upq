import Upq.Aq.MatrixEuler
import Upq.Aq.Transitivity

/-! # The noncompact rectangles of an ordered block parabolic

A rectangle joins an upper row in one block to a lower row in
another. The earlier block contributes a Schur factor and the later
one its dual. Either dimension may be zero. -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q a b n m : ℕ} {J : Columns} {G : UnitaryPair p q}
  {X Y : Representations.{0} G.pair} {M : ℤ} {x y : Row}

namespace Two
abbrev Sequence := ℕ → ℤ

@[ext] structure Part (n m : ℕ) where
  f : Sequence
  nonneg : ∀ i, 0 ≤ f i
  dec : Antitone f
  pad : ∀ i, n ≤ i ∨ m ≤ i → f i = 0

theorem Part.eq_of_values {u v : Part n m} (h : ∀ i : Fin n, u.f i = v.f i) : u = v := by
  refine Part.ext (funext fun i ↦ ?_)
  by_cases hi : i < n
  · exact h ⟨i,hi⟩
  rw [u.pad i (.inl (le_of_not_gt hi)),v.pad i (.inl (le_of_not_gt hi))]

end Two

namespace Rectangles
open Two

structure Space (J : Columns) where
  u : Fin J.length
  d : Fin J.length
  diff : u ≠ d

structure System (J : Columns) where
  first : Space J
  second : Space J
  distinct : first.u ≠ second.u ∨ first.d ≠ second.d
  covers : ∀ i j : Fin J.length, i ≠ j → 0 < J[i].r → 0 < J[j].s →
    (i = first.u ∧ j = first.d) ∨ (i = second.u ∧ j = second.d)

variable (A : Space J) (R : System J)

abbrev Space.Partition := Part J[A.u].r J[A.d].s
abbrev System.Terms := R.first.Partition × R.second.Partition

/-- The partition or its contragredient, padded to the given size. -/
def weight (f : Sequence) (m : ℕ) (i j : Fin n) (l : ℕ) :=
  if i < j then f l else -f (m-1-l)

def Space.atTop (t : A.Partition) (i : Fin J.length) (l : ℕ) :=
  if i = A.u then weight t.f J[i].r i A.d l else 0

def Space.atBottom (t : A.Partition) (i : Fin J.length) (l : ℕ) :=
  if i = A.d then weight t.f J[i].s i A.u l else 0

/-- The two coordinates of the character times the determinant
of the noncompact nilradical. -/
def topBase (J : Columns) (i : Fin J.length) :=
  exponent J i + lower (J.drop (i.val+1)) - lower (J.take i.val)

def botBase (J : Columns) (i : Fin J.length) :=
  exponent J i + upper (J.drop (i.val+1)) - upper (J.take i.val)

def tops (t : R.Terms) (i : Fin J.length) : Row :=
  List.ofFn fun l : Fin J[i].r ↦ topBase J i + R.first.atTop t.1 i l + R.second.atTop t.2 i l

def bots (t : R.Terms) (i : Fin J.length) : Row :=
  List.ofFn fun l : Fin J[i].s ↦ botBase J i + R.first.atBottom t.1 i l + R.second.atBottom t.2 i l

def dual (t : A.Partition) (i : Fin J.length) : Row × Row :=
  (List.ofFn fun l : Fin J[i].r ↦ -A.atTop t i (J[i].r-1-l),
   List.ofFn fun l : Fin J[i].s ↦ -A.atBottom t i (J[i].s-1-l))

def piece (J : Columns) (i : Fin J.length) (x y : Row) : Row × Row :=
  ((x.drop (upper (J.take i.val))).take J[i].r,
    (y.drop (lower (J.take i.val))).take J[i].s)

def untwist (J : Columns) (i : Fin J.length) (x y : Row) : Row × Row :=
  (Row.bump (-(topBase J i)) (piece J i x y).1, Row.bump (-(botBase J i)) (piece J i x y).2)

def Split (J : Columns) (H : Blattner.Groups a b) : Prop :=
  a = upper J ∧ b = lower J ∧
  (∀ (k : Fin J.length) (i : Fin a), upper (J.take k.val) ≤ i.val →
    i.val < upper (J.take k.val) + J[k].r → H.first i = k.val) ∧
  (∀ (k : Fin J.length) (i : Fin b), lower (J.take k.val) ≤ i.val →
    i.val < lower (J.take k.val) + J[k].s → H.second i = k.val)

end Rectangles

/-! ## Compact Euler pairing for two rectangular spaces

At a scalar block the determinant gives the constant term on each
row. At one distinguished block the inducing module may be arbitrary.
Use compact tensor adjunction there, moving both Schur factors to
the test. The two mixed matrix spaces may share a compact factor
only at the distinguished block. -/

namespace Rectangles

def Names (w : Row × Row) (μ : Dominant p q) :=
  w.1.Label μ.val.top ∧ w.2.Label μ.val.bottom

theorem Names.unique {w : Row × Row} {μ ν : Dominant p q} (h : Names w μ) (h' : Names w ν) :
    μ = ν := pair_eq (h.1.equal h'.1) (h.2.equal h'.2)

structure Triple (p q : ℕ) (w u v : Row × Row) where
  test : Dominant p q
  left : Dominant p q
  right : Dominant p q
  hw : Names w test
  hu : Names u left
  hv : Names v right

def adjoint (G : UnitaryPair p q) (X : Representations.{0} G.pair) (w u v : Row × Row) : ℕ :=
  if h : Nonempty (Triple p q w u v) then
    let t := Classical.choice h
    Cauchy.multiplicity G X t.test t.left t.right
  else 0

theorem adjoint_eq {w u v : Row × Row} (t : Triple p q w u v) :
    adjoint G X w u v = Cauchy.multiplicity G X t.test t.left t.right := by
  have h : Nonempty (Triple p q w u v) := ⟨t⟩
  have hw := (Classical.choice h).hw.unique t.hw
  have hu := (Classical.choice h).hu.unique t.hu
  have hv := (Classical.choice h).hv.unique t.hv
  simp only [adjoint,dif_pos h,hw,hu,hv]

inductive Input (J : Columns) where
  | line
  | factor (i : Fin J.length) {r s : ℕ} (L : UnitaryPair r s) (V : Representations.{0} L.pair)

def Input.position : Input J → Option (Fin J.length)
  | .line => none
  | .factor i _ _ => some i

def Input.realizes (P : Parabolic G J) (Z : Representations.{0} P.pair) : Input J → Prop
  | .line => P.character Z
  | .factor i (r := r) (s := s) L V =>
    J[i].r = r ∧ J[i].s = s ∧ V.IsHarishChandra ∧
    ∃ a : Nest.Within P.layout i r s, Nest.Within.Product L P a V Z

variable (R : System J) (D : Input J)
def Apart : Prop :=
  (R.first.u = R.second.u → D.position = some R.first.u) ∧
  (R.first.d = R.second.d → D.position = some R.first.d)

/-- Equality of all the exterior compact labels. -/
def Fits (x y : Row) (t : R.Terms) : Prop :=
  ∀ i : Fin J.length, D.position ≠ some i →
    piece J i x y = (tops R t i,bots R t i)

def interior (x y : Row) (t : R.Terms) : Input J → ℕ
  | .line => 1
  | .factor i L V =>
    adjoint L V (untwist J i x y) (dual R.first t.1 i) (dual R.second t.2 i)

def summand (x y : Row) (t : R.Terms) :=
  if Fits R D x y t then interior R x y t D else 0

/-- Compact Levi multiplicity in the Cauchy expansion. -/
def coefficients (z : Blattner.Weight a b) : ℕ :=
  ∑ᶠ t : R.Terms, summand R D (List.ofFn z.1) (List.ofFn z.2) t

end Rectangles

open Rectangles in
/-- Knapp–Vogan (5.108a), the compact Weyl formula, Cauchy's
decomposition of symmetric powers and compact tensor adjunction.
Both rectangles are arbitrary among the mixed block root spaces. -/
axiom External.compact_euler {P : Parabolic G J} {Z : Representations.{0} P.pair}
    (R : System J) (D : Input J) (hD : D.realizes P Z) (ha : Apart R D)
    (hz : Concentrated P Z) (hc : Y.IsHarishChandra)
    (he : Nonempty (Y ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z))
    {B : Blattner.Groups a b} (hs : Split J B)
    (μ : Dominant p q) {x : Fin a → ℤ} {y : Fin b → ℤ}
    (hx : Row.Label (List.ofFn x) μ.val.top) (hy : Row.Label (List.ofFn y) μ.val.bottom) :
    Blattner.EulerPairing B (x,y) (coefficients R D) (G.multiplicity Y μ)

end Upq.Aq

end
