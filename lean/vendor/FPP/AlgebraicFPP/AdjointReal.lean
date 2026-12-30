import AlgebraicFPP.ReductiveLevis
import ClassicalFPP.ProductLieComparison

/-! Reality of a compact action detected by a separating family of real points. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule SectionTen

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair B h}
  (K : CompactRealization A) (L : CompactRealization B)

local notation "C" => ℂ ⊗[ℝ] A
local notation "E" => productComplexificationLieEquiv g h
local notation "γ" => CoordinateConjugation.complexification A
local notation "κ" => realLieConjugation g
local notation "κ₁" => realLieConjugation h
local notation "κ₂" => realLieConjugation (g × h)


theorem evaluation_congr (k : K.K) (t : (ℂ ⊗[ℝ] g) ⊗[ℂ] (C)) :
    LinearMap.tensorComponent (K.complexPoints k).ofConv.toLinearMap
      (TensorProduct.congr (κ) (γ).equiv t) =
    (κ) (LinearMap.tensorComponent (K.complexPoints k).ofConv.toLinearMap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    rw [TensorProduct.congr_tmul,LinearMap.tensorComponent_tmul,
      LinearMap.tensorComponent_tmul,LinearEquiv.map_smulₛₗ]
    exact congrArg (fun z : ℂ ↦ z • (κ) x) (K.evaluation_conjugate k y)

/-- Reality of the adjoint coaction can be checked on the compact group. -/
theorem adjoint_real_iff :
    P.AdjointDefinedOverReal ↔ ∀ k : K.K, ∀ x,
      atPoint (K.complexPoints k).ofConv P.adjoint ((κ) x) =
      (κ) (atPoint (K.complexPoints k).ofConv P.adjoint x) := by
  constructor
  · intro hp k x
    change LinearMap.tensorComponent _ (P.adjoint.coact ((κ) x)) = _
    rw [hp x,K.evaluation_congr]
    rfl
  intro hp x
  apply tensor_eq_of_separatingPoints (B := C) (V := ℂ ⊗[ℝ] g)
    (fun k ↦ (K.complexPoints k).ofConv) K.separating
  intro k
  rw [K.evaluation_congr]
  exact hp k x

theorem product_conjugation (x : ℂ ⊗[ℝ] (g × h)) :
    (E) ((κ₂) x) = ((κ) ((E) x).1,(κ₁) ((E) x).2) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | add x y hx hy => simp only [map_add,hx,hy,Prod.fst_add,Prod.snd_add]; rfl
  | tmul z v => rcases v with ⟨x,y⟩; rfl

end ClassicalFPP.ABPTV.CompactRealization
