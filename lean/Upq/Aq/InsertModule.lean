import Upq.Aq.StageShape

/-! # Cohomological induction with one distinguished Levi factor -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q r s : ℕ} {A B I J U V : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
/-- Induce the outer characters together with the specified module in the
distinguished block. The exponent on that block is zero. -/
def Insertion (U V : Columns) (hn : 0 < p+q) (G : UnitaryPair p q) (H : UnitaryPair r s)
    (X : Representations.{0} G.pair) (Y : Representations.{0} H.pair) : Prop :=
  ∃ (P : Parabolic H (U ++ [outside p q hn (rank V)] ++ V)) (Z : Representations.{0} P.pair),
    (∃ u : Nest.Within P.layout ⟨U.length,by simp⟩ p q, Nest.Within.Product G P u X Z) ∧
      Nonempty (Y ≅ (P.N.rightInductionFunctor H.algebraic.preservesBracket P.N.degree).obj Z)

end Upq.Aq

end
