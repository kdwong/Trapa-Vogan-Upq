import AlgebraicFPP.ChangePresentation
import ClassicalFPP.WeaklyGoodRealization

/-! Independence of a normalized cohomological induction from the
presentation of the compact Levi. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic
open Representations
universe u
variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B)

/-- The same inducing vector space, normalized determinant twist, and
augmented resolution realize induction in the second presentation. -/
theorem change_inducing_presentation (S : Q.ambientPair.Presentation)
    [T : Q.ambientPair.Presentation]
    {X : Representations.{u} P.pairCoordinates} {n : ℕ}
    {Z : Representations.{u} Q.leviPair} {ξ : Module.Dual ℂ Q.C.h}
    (hz : Z.IsHarishChandra) (hi : Z.IsIrreducible)
    (hc : Q.HasLeviInfinitesimalCharacter Z ξ) (a : Q.IsCohomologicallyInduced n Z X) :
    letI := S
    ∃ Y : Representations.{u} Q.leviPair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧
      Q.HasLeviInfinitesimalCharacter Y ξ ∧ Q.IsCohomologicallyInduced n Y X := by
  obtain ⟨W,M,⟨e,he,he'⟩,hm,hd⟩ := a
  let Y := Z.changePresentation (R := Q.leviPresentation (R := T)) (S := Q.leviPresentation (R := S)) (Eq.refl Q.leviPair)
  let W' := W.changePresentation (R := Q.parabolicPresentation (R := T)) (S := Q.parabolicPresentation (R := S)) (Eq.refl Q.parabolicPair)
  let M' := M.changePresentation (S := S) (Eq.refl Q.ambientPair)
  have hy := (changePresentation_hc (R := Q.leviPresentation (R := T)) (S := Q.leviPresentation (R := S)) rfl Z).mpr hz
  have hy' := (changePresentation_irreducible (R := Q.leviPresentation (R := T)) (S := Q.leviPresentation (R := S)) rfl Z).mpr hi
  have hm' := changePresentation_coinduced (S := S) (T := Q.parabolicPresentation (R := T))
    (U := Q.parabolicPresentation (R := S)) rfl M rfl hm
  have hd' := changePresentation_derivedZuckerman (S := S) rfl M hd
  refine ⟨Y,hy,hy',hc,W',M',⟨e,he,?_⟩,hm',hd'⟩
  unfold W' Y
  rw [coact_changePresentation (R := Q.parabolicPresentation (R := T))
        (S := Q.parabolicPresentation (R := S)) rfl W,
      coact_changePresentation (R := Q.leviPresentation (R := T))
        (S := Q.leviPresentation (R := S)) rfl Z]
  exact he'

end ClassicalFPP.ProperThetaStableParabolic
