import ClassicalFPP.SectionFourCompactHopfEquivalence
import ClassicalFPP.SectionFourCompactPointSeparation
import ClassicalFPP.RationalPointSmoothness
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import LieGroups.LinearLieAlgebra
import Mathlib.Analysis.Matrix.Normed

/-! Smooth evaluation of all original rational compact coordinate
functions on the actual complex general linear matrix group. -/

noncomputable section
open Matrix TauCeti.GeneralLinear WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix.GeneralLinearGroup (Fin n) ℂ
local notation "O" => coordinateHopfAlgebra ℂ n
local notation "I" => 𝓘(ℝ, M)

private local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff

private theorem generalLinear_entry_contMDiff (i j : Fin n) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : G ↦ g.val i j) := by
  let L : M →ₗ[ℂ] ℂ :=
    (LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.proj i : M →ₗ[ℂ] (Fin n → ℂ))
  exact (L.toContinuousLinearMap.restrictScalars ℝ).contMDiff.comp Units.contMDiff_val

/-- The actual matrix-evaluation homomorphism of the general linear
coordinate Hopf algebra. -/
def generalLinearComplexPoint : G →* WithConv (O →ₐ[ℂ] ℂ) :=
  (pointsMulEquiv (R := ℂ) n).symm.toMonoidHom

theorem generalLinearComplexPoint_matrix (g : G) (i j : Fin n) :
    (generalLinearComplexPoint n g).ofConv (genericMatrix ℂ n i j) = g.val i j := by
  rw [genericMatrix_apply]
  exact generalLinearToPoint_apply n g i j

theorem generalLinearComplexPoint_antipode_matrix (g : G) (i j : Fin n) :
    (generalLinearComplexPoint n g).ofConv
      (HopfAlgebra.antipode ℂ (genericMatrix ℂ n i j)) = (g⁻¹).val i j := by
  rw [genericMatrix_apply]
  have h := coe_inv_pointsMulEquiv_apply
    n (generalLinearComplexPoint n g) i j
  simpa only [generalLinearComplexPoint, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply] using h.symm

/-- Every regular function, including every inverse-determinant term,
is smooth in the original general linear units atlas. -/
theorem generalLinearComplexPoint_contMDiff (a : O) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g ↦ (generalLinearComplexPoint n g).ofConv a) := by
  let S : Subalgebra ℂ O :=
    { carrier := {b | ContMDiff I 𝓘(ℝ, ℂ) ∞
        (fun g : G ↦ (generalLinearComplexPoint n g).ofConv b)}
      mul_mem' := fun hb hc ↦ by
        apply (hb.mul hc).congr
        intro g
        exact map_mul (generalLinearComplexPoint n g).ofConv _ _
      add_mem' := fun hb hc ↦ by
        apply (hb.add hc).congr
        intro g
        exact map_add (generalLinearComplexPoint n g).ofConv _ _
      algebraMap_mem' := fun c ↦ by
        apply (contMDiff_const : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun _ : G ↦ c)).congr
        intro g
        simpa using (generalLinearComplexPoint n g).ofConv.commutes c }
  have hx : Algebra.adjoin ℂ
      (Set.range (fun ij : Fin n × Fin n ↦
        coordinateHopfAlgebraAlgEquiv ℂ n (coordinateRingMap ℂ n (MvPolynomial.X ij))) ∪
      Set.range (fun ij : Fin n × Fin n ↦
        HopfAlgebra.antipode ℂ
          (coordinateHopfAlgebraAlgEquiv ℂ n (coordinateRingMap ℂ n (MvPolynomial.X ij))))) ≤ S := by
    apply Algebra.adjoin_le
    rintro b (⟨⟨i,j⟩, rfl⟩ | ⟨⟨i,j⟩, rfl⟩)
    · change ContMDiff I 𝓘(ℝ, ℂ) ∞
        (fun g : G ↦ (generalLinearComplexPoint n g).ofConv (genericMatrix ℂ n i j))
      simp only [generalLinearComplexPoint_matrix]
      exact generalLinear_entry_contMDiff n i j
    · change ContMDiff I 𝓘(ℝ, ℂ) ∞
        (fun g : G ↦ (generalLinearComplexPoint n g).ofConv
          (HopfAlgebra.antipode ℂ (genericMatrix ℂ n i j)))
      simp only [generalLinearComplexPoint_antipode_matrix]
      exact (generalLinear_entry_contMDiff n i j).comp (contMDiff_inv I ∞)
  rw [adjoin_coordinateHopfAlgebra_X_union_antipode_X] at hx
  exact hx (show a ∈ (⊤ : Subalgebra ℂ O) from trivial)

/-- Actual general linear points separate the entire coordinate algebra. -/
theorem generalLinearComplexPoint_separating :
    SeparatingPointFamily (fun g : G ↦ (generalLinearComplexPoint n g).ofConv) := by
  intro a b h
  apply generalLinearAlgebraicPointsSeparate n
  intro p
  simpa only [generalLinearComplexPoint, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, WithConv.ofConv_toConv] using
      h ((pointsMulEquiv (R := ℂ) n) (toConv p))

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n

/-- Evaluation of the original compact coordinate algebra at every
complex general linear matrix, through the proved Hopf isomorphism. -/
def originalCompactGeneralLinearPoint : G →* WithConv (A →ₐ[ℂ] ℂ) :=
  (BialgHom.mapDomain (compactGeneralLinearHopfEquiv n).symm.toBialgHom).comp
    (generalLinearComplexPoint n)

theorem originalCompactGeneralLinearPoint_apply (g : G) (a : A) :
    (originalCompactGeneralLinearPoint n g).ofConv a =
      (generalLinearComplexPoint n g).ofConv ((compactGeneralLinearHopfEquiv n).symm a) := rfl

/-- Every original complex algebraic point is realized by an actual
invertible complex matrix. -/
theorem originalCompactGeneralLinearPoint_surjective :
    Function.Surjective (originalCompactGeneralLinearPoint n) := by
  intro p
  let q : WithConv (O →ₐ[ℂ] ℂ) :=
    toConv (p.ofConv.comp (compactGeneralLinearHopfEquiv n).toAlgEquiv.toAlgHom)
  refine ⟨(pointsMulEquiv (R := ℂ) n) q, ?_⟩
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  rw [originalCompactGeneralLinearPoint_apply]
  change ((pointsMulEquiv (R := ℂ) n).symm ((pointsMulEquiv (R := ℂ) n) q)).ofConv
    ((compactGeneralLinearHopfEquiv n).symm a) = p.ofConv a
  rw [MulEquiv.symm_apply_apply]
  change p.ofConv ((compactGeneralLinearHopfEquiv n)
    ((compactGeneralLinearHopfEquiv n).symm a)) = p.ofConv a
  rw [BialgEquiv.apply_symm_apply]

theorem originalCompactGeneralLinearPoint_contMDiff (a : A) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞
      (fun g ↦ (originalCompactGeneralLinearPoint n g).ofConv a) :=
  generalLinearComplexPoint_contMDiff n ((compactGeneralLinearHopfEquiv n).symm a)

theorem originalCompactGeneralLinearPoint_separating :
    SeparatingPointFamily (fun g : G ↦ (originalCompactGeneralLinearPoint n g).ofConv) := by
  intro a b h
  apply compactCoordinateAlgebraicPointsSeparate n
  intro p
  obtain ⟨g, hg⟩ := originalCompactGeneralLinearPoint_surjective n (toConv p)
  have he := h g
  change (originalCompactGeneralLinearPoint n g).ofConv a =
    (originalCompactGeneralLinearPoint n g).ofConv b at he
  rw [hg] at he
  exact he

end ClassicalFPP.SectionFour
