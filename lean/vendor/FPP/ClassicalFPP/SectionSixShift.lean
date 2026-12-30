import ClassicalFPP.SectionSixResidualTrace
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.ParabolicDeterminantDifferential

/-! The rational noncompact determinant action and its orthogonal
matrix realization in the bottom-layer shift. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open ClassicalFPP.RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "V" => Q.noncompactRadicalSubspace

/-- The differential of the actual rational noncompact-radical coaction
commutes with its inclusion into the radical. -/
theorem noncompact_lieAction_inclusion (D : AlgebraicGroupLieAlgebra ℂ B) (M : V) :
    letI := Q.noncompactRadicalCoaction hC hB
    ((RationalComodule.lieAction (B := B) V D M : V) : Q.u) =
      Q.radicalAction (Q.parabolicPair.inclusion D) M.val := by
  letI := Q.radicalCoaction
  letI := Q.noncompactRadicalCoaction hC hB
  change (V).subtype (TauCeti.Comodule.coactComponent (tangentFunctional B D) M) = _
  rw [← Q.coactComponent_tangent_radical]
  have h := LinearMap.congr_fun (Q.noncompactRadicalCoaction_inclusion hC hB) M
  have he := congrArg (LinearMap.tensorComponent (tangentFunctional B D)) h
  change LinearMap.tensorComponent (tangentFunctional B D)
      (TensorProduct.map (V).subtype LinearMap.id
        ((Q.noncompactRadicalCoaction hC hB).coact M)) =
    LinearMap.tensorComponent (tangentFunctional B D) (Q.radicalCoaction.coact M.val) at he
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id] at he
  exact he

/-- Differentiation gives the ambient Lie bracket, including the actual
rational action on the noncompact radical. -/
theorem noncompact_lieAction_bracket (D : AlgebraicGroupLieAlgebra ℂ B) (M : V) :
    letI := Q.noncompactRadicalCoaction hC hB
    (((RationalComodule.lieAction (B := B) V D M : V) : Q.u) : 𝔤) =
      ⁅(Q.leviPair.inclusion D : 𝔤), (M.val : 𝔤)⁆ := by
  rw [noncompact_lieAction_inclusion Q hC hB, Q.radical_lie]
  have h := congrArg (fun f : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ 𝔤 ↦ f D)
    (Q.parabolic_inclusion.trans Q.levi_inclusion.symm)
  exact congrArg (fun X : 𝔤 ↦ ⁅X, (M.val : 𝔤)⁆) h

variable {J : Type*} [Fintype J] [DecidableEq J]
  {D₀ : CompactWeightData P} (C : BottomLayerCartan D₀ Q)

/-- Explicit orthogonal matrix coordinates identify the rational
bottom-layer determinant weight with the vanishing residual trace.
The hypotheses specify the ambient Lie map and the noncompact-radical
coordinate equivalence, rather than assume any determinant weight. -/
theorem bottomLayer_residual_shift_zero
    (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i)
    (c : J → Bool) (hc : ∀ i, c (opp i) = c i)
    (F : 𝔤 →ₗ⁅ℂ⁆ Matrix J J ℂ)
    (E : V ≃ₗ[ℂ] positiveNoncompactMatrices opp a c)
    (hE : ∀ M : V, (E M).val = F (M.val : 𝔤))
    (T : D₀.h) (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hsupport : ∀ i, a i ≠ 0 → d i = 0)
    (hT : F ((T : P.k) : 𝔤) = Matrix.diagonal d) :
    C.noncompactShift T = 0 := by
  letI := Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  let A := RationalComodule.lieAction (B := B) V (C.tangent T)
  let A' := nilradicalCartanAction opp a c d hd
  have hint (M : V) : E (A M) = A' (E M) := by
    apply Subtype.ext
    calc
      (E (A M)).val = F (((A M : V) : Q.u) : 𝔤) := hE _
      _ = F ⁅((T : P.k) : 𝔤), (M.val : 𝔤)⁆ := by
        congr 1
        rw [noncompact_lieAction_bracket Q C.ambientPoints C.leviPoints, C.tangent_eq]
      _ = ⁅F ((T : P.k) : 𝔤), F (M.val : 𝔤)⁆ := F.map_lie _ _
      _ = Matrix.diagonal d * (E M).val - (E M).val * Matrix.diagonal d := by
        rw [hT, ← hE M]
        rfl
      _ = (A' (E M)).val := (nilradicalCartanAction_eq_bracket opp a c d hd (E M)).symm
  have hconj : E.conj A = A' := by
    apply LinearMap.ext
    intro N
    change E (A (E.symm N)) = A' N
    simpa only [LinearEquiv.apply_symm_apply] using hint (E.symm N)
  change LinearMap.trace ℂ V A = 0
  calc
    LinearMap.trace ℂ V A = LinearMap.trace ℂ (positiveNoncompactMatrices opp a c) (E.conj A) :=
      (LinearMap.trace_conj' A E).symm
    _ = 0 := by
      rw [hconj]
      exact residual_determinant_weight_zero opp ho a ha c hc d hd hsupport

end ClassicalFPP.SectionSix
