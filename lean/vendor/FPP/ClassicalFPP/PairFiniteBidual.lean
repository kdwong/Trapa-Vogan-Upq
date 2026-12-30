import ClassicalFPP.PairFiniteDual

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (hA : AlgebraicPointsSeparate A)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

instance finiteDualModule_finite : FiniteDimensional ℂ (finiteDualModule hA T).V :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))

/-- Evaluation identifies a finite-dimensional joint module with its double contragredient. -/
def finiteDualModuleBidualIso :
    T ≅ finiteDualModule hA (finiteDualModule hA T) := by
  let U := finiteDualModule hA T
  let V := finiteDualModule hA U
  let e : T.V ≃ₗ[ℂ] V.V := Module.evalEquiv ℂ T.V
  refine isoOfLinearEquiv e ⟨?_, ?_⟩
  · intro x v
    apply LinearMap.ext
    intro f
    change (show Module.Dual ℂ T.V from f) (T.action x v) = (show Module.Dual ℂ U.V from V.action x (e v)) f
    erw [finiteDualModule_action_apply hA U]
    change (show Module.Dual ℂ T.V from f) (T.action x v) = -(show Module.Dual ℂ T.V from U.action x f) v
    erw [finiteDualModule_action_apply hA T, neg_neg]
  · symm
    apply colinear_of_algebraicPoints hA
    intro p v
    let r : WithConv (A →ₐ[ℂ] ℂ) := toConv p
    apply LinearMap.ext
    intro f
    change (show Module.Dual ℂ T.V from f) (atPoint r.ofConv T.coaction v) = (show Module.Dual ℂ U.V from atPoint r.ofConv V.coaction (e v)) f
    erw [finiteDualModule_atPoint hA U]
    change (show Module.Dual ℂ T.V from f) (atPoint r.ofConv T.coaction v) = (show Module.Dual ℂ T.V from atPoint (r⁻¹).ofConv U.coaction f) v
    erw [finiteDualModule_atPoint hA T, inv_inv]

end ClassicalFPP.Representations
