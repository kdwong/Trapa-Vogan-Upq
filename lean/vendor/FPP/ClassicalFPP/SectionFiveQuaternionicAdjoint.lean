import ClassicalFPP.SectionFiveQuaternionicProductDefining
import ClassicalFPP.SectionFourCompactOriginalAdjoint

/-! The original quaternionic signature Lie algebra has its rational compact adjoint action. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
local instance : LinearOrder (Fin p ⊕ Fin q) := inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "K" => quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] K
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)
local notation "V" => Idx → ℂ
local notation "N" => Matrix Idx Idx ℂ
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))
local notation "e" => quaternionicSymplecticComplexification
  (signaturePlaneSign (Fin p) (Fin q)) (signaturePlaneSign_square (Fin p) (Fin q))
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)
local notation "D" => quaternionicCompactProductDefining p q
local notation "hB" => quaternionicCompactProductAlgebraicPointsSeparate p q

local instance : Group Points := AlgHom.convGroup (R := ℂ) (A := B) (C := ℂ)

def quaternionicCompactProductPoints : Points →* Matrix.symplecticGroup (Fin p ⊕ Fin q) ℂ where
  toFun k := ⟨rationalDefiningPointMatrix D k, by
    rw [rationalDefiningPointMatrix_eq, quaternionicCompactProductDefining_coefficients]
    exact quaternionicCompactProductMatrix_symplectic p q k.ofConv⟩
  map_one' := Subtype.ext (map_one (rationalDefiningPointMatrix D))
  map_mul' k l := Subtype.ext (map_mul (rationalDefiningPointMatrix D) k l)

theorem quaternionicCompactProductPoints_matrix (k : Points) :
    (quaternionicCompactProductPoints p q k).val =
      LinearMap.toMatrixAlgEquiv' (atPoint k.ofConv D) := rfl

private def originalAdjointPoint (k : Points) (X : G) : G :=
  (e).symm ⟨(quaternionicCompactProductPoints p q k).val * ((e) X).val *
    (quaternionicCompactProductPoints p q k⁻¹).val, by
      rw [map_inv]
      exact symplecticLie_conjugation_mem _ ((e) X)⟩

private def originalAdjointLinear : G →ₗ[ℂ] Module.End ℂ V :=
  (LinearMap.toMatrixAlgEquiv'.symm.toLinearEquiv : N ≃ₗ[ℂ] Module.End ℂ V).toLinearMap.comp
    ((LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ).toSubmodule.subtype.comp (e).toLinearEquiv.toLinearMap)

private theorem originalAdjointLinear_injective : Function.Injective (originalAdjointLinear p q) :=
  LinearMap.toMatrixAlgEquiv'.symm.injective.comp (Subtype.val_injective.comp (e).injective)

private theorem originalAdjoint_exists :
    ∃ d : RationalRepresentation K G,
      (letI := d; letI := homComodule D D hB;
        ∃ F : Hom ℂ B G (Module.End ℂ V), F.toLinearMap = originalAdjointLinear p q) ∧
      ∀ k X, atPoint k d X = originalAdjointPoint p q (toConv k) X := by
  apply coaction_and_inclusion_of_point_injection hB (homComodule D D hB)
    (originalAdjointLinear p q) (originalAdjointLinear_injective p q)
    (fun k X ↦ originalAdjointPoint p q (toConv k) X)
  intro k X
  let t : Module.End ℂ V ≃ₐ[ℂ] N := LinearMap.toMatrixAlgEquiv'
  change atPoint k (homComodule D D hB) (t.symm (((e) X).val)) =
    t.symm (((e) (originalAdjointPoint p q (toConv k) X)).val)
  have hx : ((e) (originalAdjointPoint p q (toConv k) X)).val =
      (quaternionicCompactProductPoints p q (toConv k)).val * ((e) X).val *
        (quaternionicCompactProductPoints p q (toConv k)⁻¹).val :=
    congrArg Subtype.val ((e).apply_symm_apply _)
  rw [hx, quaternionicCompactProductPoints_matrix, quaternionicCompactProductPoints_matrix]
  rw [map_mul, map_mul, t.symm_apply_apply, t.symm_apply_apply]
  apply LinearMap.ext
  intro v
  exact homComodule_atPoint D D hB (toConv k) (t.symm (((e) X).val)) v

@[instance_reducible] def quaternionicCompactOriginalAdjoint : RationalRepresentation K G :=
  Classical.choose (originalAdjoint_exists p q)

def quaternionicCompactOriginalAdjointInclusion :
    letI := quaternionicCompactOriginalAdjoint p q
    letI := homComodule D D hB
    Hom ℂ B G (Module.End ℂ V) :=
  Classical.choose (Classical.choose_spec (originalAdjoint_exists p q)).1

theorem quaternionicCompactOriginalAdjointInclusion_linear :
    letI := quaternionicCompactOriginalAdjoint p q
    letI := homComodule D D hB
    (quaternionicCompactOriginalAdjointInclusion p q).toLinearMap = originalAdjointLinear p q :=
  Classical.choose_spec (Classical.choose_spec (originalAdjoint_exists p q)).1

theorem quaternionicCompactOriginalAdjoint_atPoint (k : Points) (X : G) :
    ((e) (atPoint k.ofConv (quaternionicCompactOriginalAdjoint p q) X)).val =
      (quaternionicCompactProductPoints p q k).val * ((e) X).val *
        (quaternionicCompactProductPoints p q k⁻¹).val := by
  have h := (Classical.choose_spec (originalAdjoint_exists p q)).2 k.ofConv X
  exact (congrArg (fun Y : G ↦ ((e) Y).val) h).trans
    (congrArg Subtype.val ((e).apply_symm_apply _))

end ClassicalFPP.SectionFive
