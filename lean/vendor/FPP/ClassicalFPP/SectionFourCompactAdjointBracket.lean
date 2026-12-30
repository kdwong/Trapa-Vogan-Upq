import ClassicalFPP.SectionFourCompactOriginalAdjoint

/-! Bracket preservation by the constructed original rational adjoint coaction. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r
local notation "N" => Matrix Idx Idx ℂ
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "G" => ℂ ⊗[ℝ] spR
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)

private theorem compact_conjugation_bracket (a b X Y : N) (hba : b * a = 1) :
    a * (X * Y - Y * X) * b =
      (a * X * b) * (a * Y * b) - (a * Y * b) * (a * X * b) := by
  have hm (P Q : N) : (a * P * b) * (a * Q * b) = a * (P * Q) * b := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc b a, hba, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, hm X Y, hm Y X]

theorem compactOriginalAdjoint_lie (p : Points) (X Y : G) :
    atPoint p.ofConv (compactOriginalAdjoint r) ⁅X, Y⁆ =
      ⁅atPoint p.ofConv (compactOriginalAdjoint r) X,
        atPoint p.ofConv (compactOriginalAdjoint r) Y⁆ := by
  let e := symplecticComplexification (I := Fin r)
  let a := (compactSymplecticDefiningPoints r p).val.val
  let b := (compactSymplecticDefiningPoints r p⁻¹).val.val
  have hg : compactSymplecticDefiningPoints r p⁻¹ * compactSymplecticDefiningPoints r p = 1 := by
    rw [← map_mul (compactSymplecticDefiningPoints r), inv_mul_cancel p, map_one]
  have hba : b * a = 1 :=
    congrArg (fun g : symplecticComplexCompact (I := Fin r) ↦ g.val.val) hg
  apply e.injective
  change e (atPoint p.ofConv (compactOriginalAdjoint r) ⁅X, Y⁆) =
    e ⁅atPoint p.ofConv (compactOriginalAdjoint r) X,
      atPoint p.ofConv (compactOriginalAdjoint r) Y⁆
  rw [LieEquiv.map_lie]
  apply Subtype.ext
  change (e (atPoint p.ofConv (compactOriginalAdjoint r) ⁅X, Y⁆)).val =
    (e (atPoint p.ofConv (compactOriginalAdjoint r) X)).val *
        (e (atPoint p.ofConv (compactOriginalAdjoint r) Y)).val -
      (e (atPoint p.ofConv (compactOriginalAdjoint r) Y)).val *
        (e (atPoint p.ofConv (compactOriginalAdjoint r) X)).val
  rw [compactOriginalAdjoint_atPoint, compactOriginalAdjoint_atPoint,
    compactOriginalAdjoint_atPoint, LieEquiv.map_lie]
  exact compact_conjugation_bracket r a b (e X).val (e Y).val hba

def compactOriginalBracketHom :
    letI := compactOriginalAdjoint r
    letI := tensor ℂ A G G
    Hom ℂ A (G ⊗[ℂ] G) G := by
  letI := compactOriginalAdjoint r
  letI := tensor ℂ A G G
  let L := TensorProduct.lift (LieAlgebra.ad ℂ G).toLinearMap
  refine ⟨L, ?_⟩
  apply colinear_of_algebraicPoints (compactCoordinateAlgebraicPointsSeparate r)
  intro p z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul X Y =>
    rw [atPoint_tensor p (compactOriginalAdjoint r) (compactOriginalAdjoint r) X Y]
    change ⁅atPoint p (compactOriginalAdjoint r) X, atPoint p (compactOriginalAdjoint r) Y⁆ =
      atPoint p (compactOriginalAdjoint r) ⁅X, Y⁆
    exact (compactOriginalAdjoint_lie r (toConv p) X Y).symm

theorem compactOriginalAdjoint_bracket :
    letI := compactOriginalAdjoint r
    letI := tensor ℂ A G G
    ∃ F : Hom ℂ A (G ⊗[ℂ] G) G,
      F.toLinearMap = TensorProduct.lift (LieAlgebra.ad ℂ G).toLinearMap :=
  ⟨compactOriginalBracketHom r, rfl⟩

end ClassicalFPP.SectionFour
