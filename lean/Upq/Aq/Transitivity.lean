import Upq.Aq.LeviIdentification
import Upq.Aq.SingleRow

/-! # Induction in stages for compatible parabolics -/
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
open Nest

/-- The ordinary exponents satisfy (114). The last term is the sum of
the sizes of the blocks strictly between the two chosen blocks. -/
def Mediocre (J : Columns) : Prop :=
  ∀ i j : Fin J.length, i < j →
    -max (J[i].size : ℤ) J[j].size - rank ((J.drop (i.val + 1)).take (j.val - (i.val + 1))) ≤
      exponent J i - exponent J j

theorem admissible_iff_mediocre : Admissible J ↔ Mediocre J := by
  rw [Admissible,List.pairwise_iff_get,Mediocre]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun hij ↦ ?_
  have h := congrArg rank
    (List.take_append_drop (j.val - (i.val + 1)) (J.drop (i.val + 1)))
  rw [rank_append,List.drop_drop,Nat.add_sub_of_le (show i.val + 1 ≤ j.val from hij),
    List.drop_eq_getElem_cons j.isLt,rank_cons] at h
  change -|(J[i.val].size : ℤ) - J[j.val].size| ≤ J[i.val].center - J[j.val].center ↔
    -max (J[i.val].size : ℤ) J[j.val].size - rank ((J.drop (i.val + 1)).take (j.val - (i.val + 1))) ≤
    J[i.val].low - rank (J.drop (i.val + 1)) - (J[j.val].low - rank (J.drop (j.val + 1)))
  simp only [Column.center,Column.high]
  rcases le_total (J[i.val].size : ℤ) J[j.val].size with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e),max_eq_right e]
    omega
  rw [abs_of_nonneg (sub_nonneg.mpr e),max_eq_left e]
  omega

def Concentrated (P : Parabolic G I) (Z : Representations.{0} P.pair) : Prop :=
  ∀ j : ℕ, j ≠ P.N.degree → Subsingleton ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z).V

namespace External

/-- Trapa, Theorem 3.1(b), in the mediocre range. -/
axiom trapa (P : Parabolic G I) (Z : Representations.{0} P.pair)
    (hs : Signature I p q) (ha : Mediocre I) (hz : P.character Z) :
    Concentrated P Z ∧ ∀ {X : Representations.{0} G.pair},
      Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z) →
      Nontrivial X.V → X.IsHarishChandra ∧ X.IsIrreducible

theorem mediocre {X : Representations.{0} G.pair} (h : Signature J p q) (ha : Admissible J)
    (hi : Induces G J X) (hn : Nontrivial X.V) :
    X.IsHarishChandra ∧ X.IsIrreducible := by
  obtain ⟨P,Z,hz,he⟩ := hi
  exact (trapa P Z h (admissible_iff_mediocre.mp ha) hz).2 he hn

/-- The spectral sequence for normalized right induction in stages
(Vogan, Proposition 6.3.6). Each inner degree is tensored with the
character on the unchanged blocks. -/
axiom stageSequence {P : Parabolic H A} {Q : Parabolic H B}
    {R : Parabolic G I} {k : Fin B.length} {u : Within Q.layout k p q}
    (h : Compatible P Q R u) {Z : Representations.{0} P.pair} {W : Representations.{0} R.pair}
    (hz : P.character Z) (hw : R.character W) :
    ∃ E : E₂CohomologicalSpectralSequenceNat (Representations.{0} H.pair),
      FirstQuadrant.Abuts E (fun n ↦
        (P.N.rightInductionFunctor H.algebraic.preservesBracket n).obj Z) ∧
      ∀ j : ℕ, ∃ V : Representations.{0} Q.pair,
        Within.Product G Q u ((R.N.rightInductionFunctor G.algebraic.preservesBracket j).obj W) V ∧
        ∀ i : ℕ, Nonempty ((E.page 2).X (i,j) ≅
          (Q.N.rightInductionFunctor H.algebraic.preservesBracket i).obj V)

/-- Concentration for the inner induction suffices in every outer range. -/
theorem inductionInStages {P : Parabolic H A} {Q : Parabolic H B}
    {R : Parabolic G I} {k : Fin B.length} {u : Within Q.layout k p q}
    (h : Compatible P Q R u) {Z : Representations.{0} P.pair} {W : Representations.{0} R.pair}
    {X : Representations.{0} G.pair} {V : Representations.{0} Q.pair}
    (hz : P.character Z) (hw : R.character W) (hc : Concentrated R W)
    (he : Nonempty (X ≅ (R.N.rightInductionFunctor G.algebraic.preservesBracket R.N.degree).obj W))
    (hv : Within.Product G Q u X V) :
    Nonempty ((P.N.rightInductionFunctor H.algebraic.preservesBracket P.N.degree).obj Z ≅
      (Q.N.rightInductionFunctor H.algebraic.preservesBracket Q.N.degree).obj V) := by
  obtain ⟨E,hs,hE⟩ := stageSequence h hz hw
  have row : FirstQuadrant.OneRow E R.N.degree := by
    intro i j hj
    obtain ⟨L,hl,he⟩ := hE j
    exact (Q.induction_isZero i (hl.isZero (hc j hj))).of_iso (he i).some
  obtain ⟨L,hl,hL⟩ := hE R.N.degree
  obtain ⟨f⟩ := hl.iso hv he.some.symm
  obtain ⟨e⟩ := row.collapse hs Q.N.degree
  rw [h.degree]
  exact ⟨e ≪≫ (hL Q.N.degree).some ≪≫
    (Q.N.rightInductionFunctor H.algebraic.preservesBracket Q.N.degree).mapIso f⟩

end External
end Upq.Aq
