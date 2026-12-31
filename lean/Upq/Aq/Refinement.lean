import Upq.Aq.LeviIdentification

/-! # Compatibility of a refinement of one Levi block -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q r s : ℕ} {A B I J U V : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}

namespace Nest
open Finset Rows

/-- Compatibility of a refinement inside one block. The projection to
that block is its principal submatrix. Both the inducing character and
the character of the top exterior power of the nilradical are compared
on the Lie algebra and on the compact group. -/
structure Compatible (P : Parabolic H A) (Q : Parabolic H B)
    (R : Parabolic G I) {k : Fin B.length} (u : Within Q.layout k p q) : Prop where
  block : B[k].r = p ∧ B[k].s = q
  exponent_zero : exponent B k = 0
  roots : ∀ i j, P.layout.block i < P.layout.block j ↔ Q.layout.block i < Q.layout.block j ∨
    ∃ a b, u.idx a = i ∧ u.idx b = j ∧ R.layout.block a < R.layout.block b
  upper : ∀ x, x ∈ P.N.parabolic ↔ x ∈ Q.N.parabolic ∧ u.corner G H x ∈ R.N.parabolic
  diagonal : ∀ x, x ∈ P.levi ↔ x ∈ Q.levi ∧ u.corner G H x ∈ R.levi
  projection : ∀ x : P.N.parabolic, u.corner G H (P.N.projection x).val =
    (R.N.projection ⟨u.corner G H x.val,((upper _).mp x.property).2⟩).val
  unaltered : ∀ (x : P.N.parabolic) i j, (i ∉ Set.range u.idx ∨ j ∉ Set.range u.idx) →
    H.coords.lie (P.N.projection x).val i j =
      H.coords.lie (Q.N.projection ⟨x.val,((upper _).mp x.property).1⟩).val i j
  line : ∀ x, P.layout.traces x =
    Q.layout.traces x + R.layout.traces (x.submatrix u.idx u.idx)
  determinant : ∀ x : P.N.parabolic, P.N.determinant.differential x =
    Q.N.determinant.differential ⟨x.val,((upper _).mp x.property).1⟩ +
    R.N.determinant.differential ⟨u.corner G H x.val,((upper _).mp x.property).2⟩
  compact : ∃ (f : Q.B →ₐc[ℂ] P.B) (g : R.B →ₐc[ℂ] P.B),
    (∀ a, f (Q.N.compact.coordinate a) = P.N.compact.coordinate a) ∧
    (∀ i j, g (R.N.compact.coordinate (G.coords.compactCoordinateMatrix i j)) =
      P.N.compact.coordinate (H.coords.compactCoordinateMatrix (u.idx i) (u.idx j))) ∧
    (P.realized.char.value : P.B) = f Q.realized.char.value * g R.realized.char.value ∧
    (P.N.determinant.value : P.B) = f Q.N.determinant.value * g R.N.determinant.value
  degree : P.N.degree = Q.N.degree + R.N.degree

theorem Segment.Agrees.compatible {T : Segment p q} {P : Parabolic H T.fine}
    {Q : Parabolic H T.coarse} {R : Parabolic G T.inner} {u : Within Q.layout T.mid p q}
    (h : Segment.Agrees u P.layout.block R.layout.block) :
    Compatible P Q R u := by
  refine ⟨?_,T.mid_exp,h.roots,h.upper,h.diagonal,h.projection,h.unaltered,h.line,h.determinant,
    h.characters,?_⟩
  · rw [T.mid_eq]
    exact ⟨rfl,rfl⟩
  rw [P.degree_eq,Q.degree_eq,R.degree_eq,T.segment_degree]

end Nest

def Concentrated (P : Parabolic G I) (Z : Representations.{0} P.pair) : Prop :=
  ∀ j : ℕ, j ≠ P.N.degree → Subsingleton ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z).V

end Upq.Aq
end
