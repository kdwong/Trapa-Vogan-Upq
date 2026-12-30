import Upq.Aq.CompactTests
import Upq.Aq.RootCount
import Upq.Aq.ArbitraryCharacter

/-! # The converse for an arbitrary character and properties of the image -/

noncomputable section
open Langlands.RealCoveringGroups
open ClassicalFPP CategoryTheory

namespace Upq.Aq
variable {p q : ℕ} {G : UnitaryPair p q} {J : Columns} {X : Representations.{0} G.pair}

/-- The weakly fair implication requires neither an infinitesimal
character hypothesis on the image nor a nonvanishing hypothesis. -/
theorem Parabolic.weakly_fair_unitary (P : Parabolic G J) {Z : Representations.{0} P.pair}
    (hz : Module.finrank ℂ Z.V = 1) (hf : P.WeakDominance Z) :
    ((P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z).IsUnitarizable
      G.context.conjugation := by
  obtain ⟨w,hw⟩ := P.character_exists hz
  exact External.weaklyFair (P.assign w) Z (P.assign w).theta_stable hw
    (P.unitary_line hz) (((P.assign w).weakDominance_iff hw).mp ((P.assign_dominance w).mpr hf))

theorem Presentation.integral (h : Presentation G X) : G.IntegralCharacter X := by
  obtain ⟨_,J,_,_,hi⟩ := h
  exact spectrum_iff.mpr ⟨entries J,hi.spectrum⟩

theorem Presentation.simple (h : Presentation G X) :
    X.IsHarishChandra ∧
      X.IsIrreducible := by
  obtain ⟨hn,_,hs,hf,hi⟩ := h
  exact External.mediocre hs hf.admissible hi hn

/-- All four conditions are consequences of a nonzero presentation. -/
theorem Presentation.properties (h : Presentation G X) :
    X.IsHarishChandra ∧
      X.IsIrreducible ∧ G.IntegralCharacter X ∧
      X.IsUnitarizable G.context.conjugation :=
  ⟨h.simple.1,h.simple.2,h.integral,h.unitary⟩

end Upq.Aq

end

/-! # Theorem 1.3. Unitarity and weakly fair character induction -/

noncomputable section
open Langlands.RealCoveringGroups
open ClassicalFPP CategoryTheory
namespace Upq

/-- Theorem 1.3. The infinitesimal character is integral up to permutation.
Repetitions are allowed. There is no hypothesis on a lowest compact type. -/
theorem theorem13 {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (hc : X.IsHarishChandra)
    (hirr : X.IsIrreducible) (hint : G.IntegralCharacter X) :
    X.IsUnitarizable G.context.conjugation ↔ Aq.Presentation G X :=
  Aq.Pf.criterion.theorem13 G X hc hirr hint

theorem weakly_fair_characters {p q : ℕ} (G : UnitaryPair p q) : G.Theorem13 :=
  theorem13 G

/-- The ordered Levi, the inducing determinant line and the derived
degree are explicit. Nonvanishing follows from irreducibility. -/
theorem theorem13_explicit {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (hc : X.IsHarishChandra)
    (hirr : X.IsIrreducible) (hint : G.IntegralCharacter X) :
    X.IsUnitarizable G.context.conjugation ↔
      ∃ J : Aq.Columns, Aq.Signature J p q ∧ Aq.Fair J ∧
        ∃ (P : Aq.Parabolic G J) (Z : Representations.{0} P.pair),
          P.character Z ∧ Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z) := by
  rw [theorem13 G X hc hirr hint]
  exact ⟨And.right,fun h ↦ ⟨hirr.1,h⟩⟩

/-- The middle degree in terms of the sizes of the compact blocks.
The recursion defining `degree` sums rᵢrⱼ + sᵢsⱼ over i < j. -/
theorem theorem13_degree {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (hc : X.IsHarishChandra)
    (hirr : X.IsIrreducible) (hint : G.IntegralCharacter X) :
    X.IsUnitarizable G.context.conjugation ↔
      ∃ J : Aq.Columns, Aq.Signature J p q ∧ Aq.Fair J ∧
        ∃ (P : Aq.Parabolic G J) (Z : Representations.{0} P.pair),
          P.character Z ∧
            Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket (Aq.degree J)).obj Z) := by
  simpa only [Aq.Parabolic.degree_eq] using theorem13_explicit G X hc hirr hint

/-- The root form of Theorem 1.3. The inducing line has a positive
definite invariant Hermitian form for the induced real structure, and
λ + ρ(𝔲) pairs nonnegatively with every root of the nilradical. -/
theorem theorem13_roots {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (hc : X.IsHarishChandra)
    (hirr : X.IsIrreducible) (hint : G.IntegralCharacter X) :
    X.IsUnitarizable G.context.conjugation ↔
      ∃ J : Aq.Columns, Aq.Signature J p q ∧
        ∃ (P : Aq.Parabolic G J) (Z : Representations.{0} P.pair),
          P.ThetaStable ∧ P.character Z ∧ Z.IsUnitarizable P.conjugation ∧
          P.WeaklyFair ∧ Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z) :=
  (theorem13 G X hc hirr hint).trans (Aq.presentation_iff hirr.1)

/-- Theorem 1.3 with an arbitrary one-dimensional unitary representation
of the Levi. The weakly fair inequalities are evaluated directly on the
differential of this representation. -/
theorem theorem13_characters {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (hc : X.IsHarishChandra)
    (hirr : X.IsIrreducible) (hint : G.IntegralCharacter X) :
    X.IsUnitarizable G.context.conjugation ↔
      ∃ (J : Aq.Columns) (P : Aq.Parabolic G J) (Z : Representations.{0} P.pair),
        P.ThetaStable ∧ Module.finrank ℂ Z.V = 1 ∧ Z.IsUnitarizable P.conjugation ∧
        P.WeakDominance Z ∧ Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z) :=
  (theorem13 G X hc hirr hint).trans (Aq.presentation_iff_characters hirr.1)

/-- The strings can be required to give the prescribed infinitesimal
character, with each repeated entry counted with its multiplicity. -/
theorem theorem13_spectrum {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (hc : X.IsHarishChandra)
    (hirr : X.IsIrreducible) {L : Multiset ℤ} (hs : Aq.Spectrum G X L) :
    X.IsUnitarizable G.context.conjugation ↔
      ∃ J : Aq.Columns, Aq.Signature J p q ∧ Aq.entries J = L ∧ Aq.Fair J ∧ Aq.Induces G J X := by
  rw [theorem13 G X hc hirr (Aq.spectrum_iff.mpr ⟨L,hs⟩)]
  constructor
  · rintro ⟨_,J,hj,hf,hi⟩
    exact ⟨J,hj,Aq.Spectrum.unique hirr.1 hi.spectrum hs,hf,hi⟩
  rintro ⟨J,hj,_,hf,hi⟩
  exact ⟨hirr.1,J,hj,hf,hi⟩

/-- The image of weakly fair induction from a character, after removal
of the zero module. All conditions on X are on the left. -/
theorem theorem13_image {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair) :
    (X.IsHarishChandra ∧
      X.IsIrreducible ∧ G.IntegralCharacter X ∧
      X.IsUnitarizable G.context.conjugation) ↔ Aq.Presentation G X :=
  ⟨fun ⟨hc,hi,hs,hu⟩ ↦ (theorem13 G X hc hi hs).mp hu, Aq.Presentation.properties⟩

end Upq
