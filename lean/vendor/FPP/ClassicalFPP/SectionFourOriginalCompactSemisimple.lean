import ClassicalFPP.SectionFourConstantCompactLevi
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.CompactHopfIntegral

/-! Linear reductivity of the original compact coordinate algebra. -/

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

namespace ClassicalFPP.SectionFour

/-- The original compact coordinate algebra is linearly reductive. The
constant-level compact Levi equivalence transports the separating real
evaluations of the zero-level compact matrix group. -/
theorem originalCompact_isLinearlyReductive (n : ℕ) :
    IsLinearlyReductive (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) := by
  let c : Fin n → ℝ := 0
  let e := compactConstantLevelOriginalEquiv n 0
  let ε := compactLeviRealPointHom n c
  let p := (BialgHom.mapDomain e.toBialgHom).comp ε
  apply CompactHecke.isLinearlyReductive_of_compactPoints p
  · intro a
    change Continuous (fun k ↦ (ε k).ofConv (e a))
    exact continuous_compactLeviRealPointHom_evaluation n c (e a)
  · intro a b h
    apply e.injective
    apply compactLeviRealPointHom_separating n c
    exact h

end ClassicalFPP.SectionFour
