import ClassicalFPP.DerivedZuckermanFiniteMultiplicity
import ClassicalFPP.CompactTypeDescent
import Upq.Aq.CompactCochain
import Upq.Aq.FiniteCoinduction
import SharedGK.Subquotients.FiniteSources

/-! # Admissibility of derived Zuckerman functors -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule CategoryTheory
namespace Upq.Aq.Parabolic
variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q} (P : Parabolic G J)

set_option maxHeartbeats 1100000 in
theorem admissible {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair} {n : ℕ}
    (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket n).obj Z)
    (h : FiniteTypeMultiplicities (P.N.normalizedCoinductionFunctor.obj Z).coaction) :
    FiniteTypeMultiplicities X.coaction := by
  let R := P.N.ambientPresentation
  let V := P.N.normalizedCoinductionFunctor.obj Z
  apply Representations.admissible_of_subquotient G.algebraic.linearReductivity
    (M := (P.N.rightInductionFunctor G.algebraic.preservesBracket n).obj Z)
    ⟨X,e.hom,𝟙 _,Representations.injective_of_mono e.hom,Function.surjective_id⟩
  intro m τ _
  exact G.pair.finite_zuckermanDerived_compactHom G.algebraic.separates
    G.algebraic.equivariance P.N.compact R.separates G.algebraic.preservesBracket
    P.N.ambient_bracket G.algebraic.injective G.algebraic.adjoint_differential
    R.adjoint_differential R.equivariance
    G.algebraic.linearReductivity R.linearReductivity V
    (fun W _ _ _ d ↦ finite_hom_finite_source V.coaction h W d) n _ τ

end Upq.Aq.Parabolic

end
