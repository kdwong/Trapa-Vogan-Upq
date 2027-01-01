import Upq.Statement
import AlgebraicFPP.UnitaryAngularIntegrality
import ClassicalFPP.SectionFourUnitaryReversalValidity

/-! # Vogan's θ-stable data for the unitary group -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Vogan

/-- A diagonal Levi, its compact determinant weights, and the real
differentials on the split torus. The character on a split axis
evaluates at exp(x) as exp(t x). The Levi factors are listed in
increasing order of the compact parameter. -/
structure Data (p q : ℕ) where
  length : ℕ
  r : Fin length → ℕ
  s : Fin length → ℕ
  top : Fin p → Fin length
  bottom : Fin q → Fin length
  a : Fin length → ℤ
  b : Fin length → ℤ
  t : ∀ k, Fin (min (r k) (s k)) → ℝ

namespace Data
variable {p q : ℕ} (D : Data p q)

abbrev Axis := Σ k, Fin (min (D.r k) (D.s k))
abbrev Extra := {k // D.s k < D.r k}
abbrev Index := Σ k, Fin (D.r k + D.s k)

/-- The angular differential of the restriction to a paired circle. -/
def angular (k : Fin D.length) : ℤ := D.a k + D.b k

/-- The common differential on the two axes in a plane. -/
def central (k : Fin D.length) : ℝ := (D.angular k : ℝ) / 2

/-- The determinant of the nilradical on one coordinate. -/
def trace (k : Fin D.length) : ℤ :=
  (∑ j : Fin D.length, if j < k then (D.r j : ℤ) + D.s j else 0) -
    ∑ j : Fin D.length, if k < j then (D.r j : ℤ) + D.s j else 0

/-- Vogan, Definition 6.5.1(e). -/
def lambda (k : Fin D.length) : ℝ := D.central k + (D.trace k : ℝ)/2

/-- The contribution of the noncompact roots to a highest weight. -/
def shift (n : Fin D.length → ℕ) (k : Fin D.length) : ℤ :=
  (∑ j : Fin D.length, if j < k then (n j : ℤ) else 0) -
    ∑ j : Fin D.length, if k < j then (n j : ℤ) else 0

/-- The highest weight obtained by adding twice the noncompact
half-sum to the chosen fine type, as in Vogan, Lemma 6.5.4. -/
def weight : UnitaryWeight p q :=
  ⟨fun i ↦ ((D.a (D.top i) + D.shift D.s (D.top i) : ℤ) : ℝ),
   fun i ↦ ((D.b (D.bottom i) + D.shift D.r (D.bottom i) : ℤ) : ℝ)⟩

/-- An abelian residual compact Lie algebra has at most one
unpaired coordinate on each unitary factor. -/
def Quasisplit (k : Fin D.length) : Prop :=
  ∀ i j : Fin (D.r k + D.s k - 2 * min (D.r k) (D.s k)), i = j

/-- The real rank-one tests on the determinant weights and the
centrality of the inducing differential on a residual circle.
On U(1) the exponent of the empty row is chosen equal to the other. -/
def Fine (k : Fin D.length) : Prop :=
  (∀ _ : Fin (min (D.r k) (D.s k)), |D.a k - D.b k| ≤ 1) ∧
    (D.s k < D.r k → 2 * D.a k = D.angular k) ∧
    (D.r k < D.s k → 2 * D.b k = D.angular k)

/-- The quasisplit Levi, fine type, strict compact dominance and
choice of a closed chamber for the real split differential. -/
structure Standard : Prop where
  nonempty : ∀ k, 0 < D.r k + D.s k
  rows : ∀ k, (univ.filter fun i ↦ D.top i = k).card = D.r k
  columns : ∀ k, (univ.filter fun i ↦ D.bottom i = k).card = D.s k
  top : Antitone D.top
  bottom : Antitone D.bottom
  quasisplit : ∀ k, D.Quasisplit k
  fine : ∀ k, D.Fine k
  positive : StrictMono D.lambda
  chamber : ∀ k, Antitone (D.t k)
  nonnegative : ∀ k i, 0 ≤ D.t k i

/-- The positive and negative split eigenvalues occur in opposite
positions in the ordered maximally split basis. -/
def radial (v : D.Index) : ℝ :=
  let k := v.1
  let m := min (D.r k) (D.s k)
  let j := D.r k + D.s k - 1 - v.2.val
  if h : v.2.val < m then D.t k ⟨v.2.val,h⟩ / 2
  else if e : j < m then -(D.t k ⟨j,e⟩ / 2)
  else 0

def character (v : D.Index) : ℝ := D.lambda v.1 + D.radial v

end Data
end Upq.Aq.Vogan
end
