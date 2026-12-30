import ClassicalFPP.SectionFiveQuaternionicAdjoint
import ClassicalFPP.SectionFourHomDifferential

/-! Bracket and differential compatibility for the original quaternionic Cartan pair. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private def bracketHomOfPoints {C L : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing L] [LieAlgebra ℂ L] (c : TauCeti.Comodule ℂ C L)
    (hC : AlgebraicPointsSeparate C)
    (h : ∀ (k : C →ₐ[ℂ] ℂ) (X Y : L), atPoint k c ⁅X, Y⁆ = ⁅atPoint k c X, atPoint k c Y⁆) :
    letI := c
    letI := tensor ℂ C L L
    Hom ℂ C (L ⊗[ℂ] L) L := by
  letI := c
  letI := tensor ℂ C L L
  refine ⟨TensorProduct.lift (LieAlgebra.ad ℂ L).toLinearMap, ?_⟩
  apply colinear_of_algebraicPoints hC
  intro k z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul X Y =>
    rw [atPoint_tensor k c c X Y]
    exact (h k X Y).symm

variable (p q : ℕ)
local instance : LinearOrder (Fin p ⊕ Fin q) := inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "K" => quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] K
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)
local notation "V" => Idx → ℂ
local notation "N" => Matrix Idx Idx ℂ
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "e" => quaternionicSymplecticComplexification ε hε
local notation "D" => quaternionicCompactProductDefining p q
local notation "d" => quaternionicCompactOriginalAdjoint p q
local notation "hB" => quaternionicCompactProductAlgebraicPointsSeparate p q

local instance : Group (WithConv (B →ₐ[ℂ] ℂ)) := AlgHom.convGroup (R := ℂ) (A := B) (C := ℂ)
local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

theorem quaternionicCompactProductDefining_differential (Z : AlgebraicGroupLieAlgebra ℂ B) :
    rationalDefiningDifferentialMatrix D Z =
      ((e) (quaternionicCompactOriginalTangentInclusion p q Z)).val := by
  let E := quaternionicCompactBlockCoordinates (Fin p) (Fin q)
  apply E.injective
  rw [quaternionicCompactOriginalTangentInclusion_matrix, AlgEquiv.apply_symm_apply]
  change E ((rationalDefiningCoefficientMatrix D).map (tangentFunctional B Z)) = _
  rw [quaternionicCompactProductDefining_coefficients]
  dsimp only [E]
  have hp : Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks p ℂ
      ((quaternionicCompactUniversal p).val.map ((tangentFunctional B Z).comp
        (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
          (quaternionicCompactCoordinateAlgebra q)).toCoalgHom.toLinearMap)) =
        (quaternionicCompactProductDefiningLieEquiv p q Z).1.val := by
    change _ = quaternionicCompactDefiningMatrixLieHom p
      (coordinateTangentMap (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)) Z)
    rw [quaternionicCompactDefiningMatrixLieHom_apply, coordinateTangentMap_functional]
  have hq : Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks q ℂ
      ((quaternionicCompactUniversal q).val.map ((tangentFunctional B Z).comp
        (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
          (quaternionicCompactCoordinateAlgebra q)).toCoalgHom.toLinearMap)) =
        (quaternionicCompactProductDefiningLieEquiv p q Z).2.val := by
    change _ = quaternionicCompactDefiningMatrixLieHom q
      (coordinateTangentMap (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)) Z)
    rw [quaternionicCompactDefiningMatrixLieHom_apply, coordinateTangentMap_functional]
  exact (quaternionicCompactProductMatrix_blocks p q (tangentFunctional B Z)).trans
    (congrArg₂ (fun P Q ↦ Matrix.fromBlocks P 0 0 Q) hp hq)

theorem quaternionicCompactOriginalAdjoint_differential (Z : AlgebraicGroupLieAlgebra ℂ B) (X : G) :
    letI := d
    coactComponent (tangentFunctional B Z) X = ⁅quaternionicCompactOriginalTangentInclusion p q Z, X⁆ := by
  let := D
  let := homComodule D D hB
  let := d
  let t : Module.End ℂ V ≃ₐ[ℂ] N := LinearMap.toMatrixAlgEquiv'
  have hn := differential_natural Z (quaternionicCompactOriginalAdjointInclusion p q) X
  change coactComponent (tangentFunctional B Z)
      ((quaternionicCompactOriginalAdjointInclusion p q).toLinearMap X) =
    (quaternionicCompactOriginalAdjointInclusion p q).toLinearMap
      (coactComponent (tangentFunctional B Z) X) at hn
  rw [quaternionicCompactOriginalAdjointInclusion_linear] at hn
  change coactComponent (tangentFunctional B Z) (t.symm (((e) X).val)) =
    t.symm (((e) (coactComponent (tangentFunctional B Z) X)).val) at hn
  have ht : t.symm (((e) (quaternionicCompactOriginalTangentInclusion p q Z)).val) =
      (coactComponent (tangentFunctional B Z) : Module.End ℂ V) := by
    rw [← quaternionicCompactProductDefining_differential p q Z,
      rationalDefiningDifferentialMatrix_eq D Z]
    exact t.symm_apply_apply _
  apply (e).injective
  change (e) (coactComponent (tangentFunctional B Z) X) =
    (e) ⁅quaternionicCompactOriginalTangentInclusion p q Z, X⁆
  apply Subtype.ext
  apply t.symm.injective
  rw [← hn, LieEquiv.map_lie]
  change coactComponent (tangentFunctional B Z) (t.symm (((e) X).val)) =
    t.symm (((e) (quaternionicCompactOriginalTangentInclusion p q Z)).val * ((e) X).val -
      ((e) X).val * ((e) (quaternionicCompactOriginalTangentInclusion p q Z)).val)
  rw [map_sub, map_mul, map_mul, ht]
  apply LinearMap.ext
  intro v
  exact rationalEndomorphism_differential D hB Z (t.symm (((e) X).val)) v

theorem quaternionicCompactOriginalAdjoint_lie (k : WithConv (B →ₐ[ℂ] ℂ)) (X Y : G) :
    atPoint k.ofConv d ⁅X, Y⁆ = ⁅atPoint k.ofConv d X, atPoint k.ofConv d Y⁆ := by
  let a := (quaternionicCompactProductPoints p q k).val
  let b := (quaternionicCompactProductPoints p q k⁻¹).val
  have hba : b * a = 1 := congrArg Subtype.val
    ((map_mul (quaternionicCompactProductPoints p q) k⁻¹ k).symm.trans
      ((congrArg (quaternionicCompactProductPoints p q) (inv_mul_cancel k)).trans
        (map_one (quaternionicCompactProductPoints p q))))
  have hm (P Q : N) : (a * P * b) * (a * Q * b) = a * (P * Q) * b := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc b a, hba, Matrix.one_mul]
  apply (e).injective
  change (e) (atPoint k.ofConv d ⁅X, Y⁆) = (e) ⁅atPoint k.ofConv d X, atPoint k.ofConv d Y⁆
  rw [LieEquiv.map_lie]
  apply Subtype.ext
  change ((e) (atPoint k.ofConv d ⁅X, Y⁆)).val =
    ((e) (atPoint k.ofConv d X)).val * ((e) (atPoint k.ofConv d Y)).val -
      ((e) (atPoint k.ofConv d Y)).val * ((e) (atPoint k.ofConv d X)).val
  rw [quaternionicCompactOriginalAdjoint_atPoint, quaternionicCompactOriginalAdjoint_atPoint,
    quaternionicCompactOriginalAdjoint_atPoint, LieEquiv.map_lie]
  change a * (((e) X).val * ((e) Y).val - ((e) Y).val * ((e) X).val) * b = _
  rw [Matrix.mul_sub, Matrix.sub_mul, hm, hm]

def quaternionicCompactOriginalBracketHom := bracketHomOfPoints d hB
  (fun k X Y ↦ quaternionicCompactOriginalAdjoint_lie p q (toConv k) X Y)

def originalQuaternionicSymplecticCartanPair : CartanPair K (quaternionicSymplecticRealLie ε) where
  theta := quaternionicSymplecticCartan ε hε
  isCartan := quaternionicSymplecticCartan_isCartan ε hε
  inclusion := quaternionicCompactOriginalTangentInclusion p q
  injective_inclusion := quaternionicCompactOriginalTangentInclusion_injective p q
  range_eq_fixed := quaternionicCompactOriginalTangentInclusion_range p q
  adjoint := d
  adjoint_bracket := ⟨quaternionicCompactOriginalBracketHom p q, rfl⟩
  adjoint_differential := quaternionicCompactOriginalAdjoint_differential p q

end ClassicalFPP.SectionFive
