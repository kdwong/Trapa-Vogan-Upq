import Upq.Aq.AmbientDegree
import Upq.Aq.ConcentratedStages

/-! # Induction in stages for compatible parabolics -/
noncomputable section
open ClassicalFPP CategoryTheory
open ClassicalFPP.Representations
namespace Upq.Aq
variable {p q r s : ℕ} {A B I J : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}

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
  obtain ⟨e⟩ := h.comparison hz hw he.some hv
  have hs : (Q.N.compact.stages h.ambient).coordinate = P.N.compact.coordinate :=
    DFunLike.ext _ _ h.outer_entry
  have t := concentratedStages Q.N.compact h.ambient H.algebraic.preservesBracket
    Q.N.ambient_bracket P.N.ambient_bracket (P.N.normalizedCoinductionFunctor.obj Z)
    Q.N.degree R.N.degree (h.concentrated hz hw hc)
  rw [hs,← h.degree] at t
  exact ⟨t ≪≫ (Compatible.gammaInner Q Q.N.degree).mapIso e⟩

end External
end Upq.Aq
end
