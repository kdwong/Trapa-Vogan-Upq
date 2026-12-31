import Upq.Aq.NestedDeterminant
import ClassicalFPP.RightDerivedShortExact

/-! # Induction and extension of the zero module -/

noncomputable section
open ClassicalFPP CategoryTheory
open Representations
namespace Upq.Aq
variable {p q r s : ℕ} {I J : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}

theorem Parabolic.induction_isZero (P : Parabolic H J) (j : ℕ)
    {Z : Representations.{0} P.pair} (hz : Limits.IsZero Z) :
    Limits.IsZero ((P.N.rightInductionFunctor H.algebraic.preservesBracket j).obj Z) := by
  let := HasDerivedCategory.standard (Representations.{0} P.N.ambientPair)
  let := HasDerivedCategory.standard (Representations.{0} H.pair)
  let := Representations.enoughInjectives P.N.ambient_bracket
  unfold SectionFour.RelativeNormalizedInductionData.rightInductionFunctor Representations.zuckermanDerived
  rw [Functor.comp_obj]
  exact Functor.map_isZero _ (P.N.normalizedCoinductionFunctor.map_isZero hz)

namespace Nest.Within
variable {Q : Parabolic H J} {k : Fin J.length} {u : Within Q.layout k p q}
  {X : Representations.{0} G.pair} {V : Representations.{0} Q.pair}

theorem Product.isZero (hv : Product G Q u X V) (hx : Subsingleton X.V) : Limits.IsZero V := by
  obtain ⟨f,_⟩ := hv
  exact (zero_iff V).mpr f.symm.injective.subsingleton

end Nest.Within
end Upq.Aq
end
