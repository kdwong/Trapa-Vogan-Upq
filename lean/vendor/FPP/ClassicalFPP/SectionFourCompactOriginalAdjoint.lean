import ClassicalFPP.SectionFourCompactMatrixAdjoint
import ClassicalFPP.SectionFourSymplecticNeighbors

/-! The original complexified symplectic Lie algebra carries the rational
adjoint coaction constructed from the actual compact defining representation. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

theorem symplecticLie_conjugation_mem {I : Type*} [Fintype I] [LinearOrder I]
    (g : Matrix.symplecticGroup I ℂ) (X : LieAlgebra.Symplectic.sp I ℂ) :
    g.val * X.val * (g⁻¹).val ∈ LieAlgebra.Symplectic.sp I ℂ := by
  let a := g.val
  let b := (g⁻¹).val
  have hab : a * b = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hba : b * a = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have ha : a.transpose * Matrix.J I ℂ * a = Matrix.J I ℂ :=
    SymplecticGroup.mem_iff'.mp g.property
  have hb : b.transpose * Matrix.J I ℂ * b = Matrix.J I ℂ :=
    SymplecticGroup.mem_iff'.mp (g⁻¹).property
  have h1 : a.transpose * Matrix.J I ℂ = Matrix.J I ℂ * b := by
    calc
      _ = (a.transpose * Matrix.J I ℂ) * (a * b) := by rw [hab, Matrix.mul_one]
      _ = (a.transpose * Matrix.J I ℂ * a) * b := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha]
  have h2 : b.transpose * Matrix.J I ℂ = Matrix.J I ℂ * a := by
    calc
      _ = (b.transpose * Matrix.J I ℂ) * (b * a) := by rw [hba, Matrix.mul_one]
      _ = (b.transpose * Matrix.J I ℂ * b) * a := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb]
  have hX := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at hX
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hX
  change X.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-X.val) at hX
  change a * X.val * b ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ)
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (a * X.val * b).transpose * Matrix.J I ℂ =
    Matrix.J I ℂ * (-(a * X.val * b))
  calc
    _ = b.transpose * X.val.transpose * (a.transpose * Matrix.J I ℂ) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = b.transpose * (X.val.transpose * Matrix.J I ℂ) * b := by
      rw [h1]
      simp only [Matrix.mul_assoc]
    _ = b.transpose * (Matrix.J I ℂ * (-X.val)) * b := by rw [hX]
    _ = (b.transpose * Matrix.J I ℂ) * (-X.val) * b := by simp only [Matrix.mul_assoc]
    _ = (Matrix.J I ℂ * a) * (-X.val) * b := by rw [h2]
    _ = _ := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r
local notation "N" => Matrix Idx Idx ℂ
local notation "spC" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)

def compactSymplecticAdjointPoint (p : Points) (X : spC) : spC :=
  ⟨(compactSymplecticDefiningPoints r p).val.val * X.val *
    (compactSymplecticDefiningPoints r p⁻¹).val.val, by
    have hi := congrArg (fun g : symplecticComplexCompact (I := Fin r) ↦ g.val.val)
      (map_inv (compactSymplecticDefiningPoints r) p)
    change (compactSymplecticDefiningPoints r p⁻¹).val.val =
      ((compactSymplecticDefiningPoints r p).val⁻¹).val at hi
    rw [hi]
    exact symplecticLie_conjugation_mem _ X⟩

private theorem compactSymplecticAdjoint_exists :
    ∃ d : RationalRepresentation K spC,
      (letI := d; letI := compactMatrixAdjoint r;
        ∃ F : Hom ℂ A spC N, F.toLinearMap = (spC).toSubmodule.subtype) ∧
      ∀ p X, atPoint p d X = compactSymplecticAdjointPoint r (toConv p) X := by
  apply coaction_and_inclusion_of_point_injection
    (compactCoordinateAlgebraicPointsSeparate r) (compactMatrixAdjoint r)
    (spC).toSubmodule.subtype Subtype.val_injective
    (fun p X ↦ compactSymplecticAdjointPoint r (toConv p) X)
  intro p X
  exact compactMatrixAdjoint_atPoint r (toConv p) X.val

@[instance_reducible] def compactSymplecticAdjoint : RationalRepresentation K spC :=
  Classical.choose (compactSymplecticAdjoint_exists r)

def compactSymplecticAdjointInclusion :
    letI := compactSymplecticAdjoint r
    letI := compactMatrixAdjoint r
    Hom ℂ A spC N := by
  letI := compactSymplecticAdjoint r
  letI := compactMatrixAdjoint r
  exact Classical.choose (Classical.choose_spec (compactSymplecticAdjoint_exists r)).1

theorem compactSymplecticAdjointInclusion_linear :
    letI := compactSymplecticAdjoint r
    letI := compactMatrixAdjoint r
    (compactSymplecticAdjointInclusion r).toLinearMap = (spC).toSubmodule.subtype :=
  Classical.choose_spec (Classical.choose_spec (compactSymplecticAdjoint_exists r)).1

theorem compactSymplecticAdjoint_atPoint (p : Points) (X : spC) :
    (atPoint p.ofConv (compactSymplecticAdjoint r) X).val =
      (compactSymplecticDefiningPoints r p).val.val * X.val *
        (compactSymplecticDefiningPoints r p⁻¹).val.val := by
  have h := (Classical.choose_spec (compactSymplecticAdjoint_exists r)).2 p.ofConv X
  have hv := congrArg Subtype.val h
  simpa only [toConv_ofConv, compactSymplecticAdjoint, compactSymplecticAdjointPoint] using hv

@[instance_reducible] def compactOriginalAdjoint : RationalRepresentation K (ℂ ⊗[ℝ] spR) :=
  transport (compactSymplecticAdjoint r)
    (symplecticComplexification (I := Fin r)).toLinearEquiv

theorem compactOriginalAdjoint_atPoint (p : Points) (X : ℂ ⊗[ℝ] spR) :
    (symplecticComplexification (atPoint p.ofConv (compactOriginalAdjoint r) X)).val =
      (compactSymplecticDefiningPoints r p).val.val *
        (symplecticComplexification X).val *
          (compactSymplecticDefiningPoints r p⁻¹).val.val := by
  letI := compactSymplecticAdjoint r
  letI := compactOriginalAdjoint r
  let e := symplecticComplexification (I := Fin r)
  have hn := atPoint_natural p.ofConv e.toLinearEquiv.toLinearMap
    (transportHom (compactSymplecticAdjoint r) e.toLinearEquiv).map_coact X
  change atPoint p.ofConv (compactSymplecticAdjoint r) (e X) =
    e (atPoint p.ofConv (compactOriginalAdjoint r) X) at hn
  change (e (atPoint p.ofConv (compactOriginalAdjoint r) X)).val = _
  rw [← hn, compactSymplecticAdjoint_atPoint]

end ClassicalFPP.SectionFour
