import ClassicalFPP.SectionFourSymplecticDefiningPoints
import ClassicalFPP.RationalPoints
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Compact matrix points constructed from the original rational defining
representation and its two preserved forms. -/

noncomputable section
open Matrix Module WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  {J : Type*} [Fintype J] [DecidableEq J]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)

def rationalDefiningCoefficientMatrix (E : RationalRepresentation A₀ (J → ℂ)) :
    Matrix J J A :=
  letI := E
  coefficientMatrix (C := A) (Pi.basisFun ℂ J)

def rationalDefiningPointMatrix (E : RationalRepresentation A₀ (J → ℂ)) :
    Points →* Matrix J J ℂ :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp (pointRepresentation E)

theorem rationalDefiningPointMatrix_eq (E : RationalRepresentation A₀ (J → ℂ)) (p : Points) :
    rationalDefiningPointMatrix E p = (rationalDefiningCoefficientMatrix E).map p.ofConv := by
  letI := E
  let b := Pi.basisFun ℂ J
  change LinearMap.toMatrix' (atPoint p.ofConv E) = (rationalDefiningCoefficientMatrix E).map p.ofConv
  rw [← LinearMap.toMatrix_eq_toMatrix']
  ext i j
  rw [LinearMap.toMatrix_apply]
  change b.repr (atPoint p.ofConv E (b j)) i = p.ofConv ((coefficientMatrix (C := A) b) i j)
  rw [coefficientMatrix_apply, matrixCoefficient_def]
  change b.repr (LinearMap.tensorComponent p.ofConv.toLinearMap (E.coact (b j))) i =
    p.ofConv (TensorProduct.lid ℂ A
      (TensorProduct.map (b.coord i) LinearMap.id (E.coact (b j))))
  generalize E.coact (b j) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, Finsupp.add_apply, ht, hu]
  | tmul v a => simp [Finsupp.smul_apply, smul_eq_mul, mul_comm (p.ofConv a)]

variable {I : Type*} [Fintype I] [LinearOrder I]

local notation "N" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "Sp" => Matrix.symplecticGroup I ℂ
local notation "KC" => symplecticComplexCompact (I := I)

/-- Preservation of the defining forms is stated over the original
coordinate algebra. It yields the actual compact matrix point map. -/
def rationalSymplecticDefiningPoints
    (E : RationalRepresentation A₀ ((I ⊕ I) → ℂ))
    (hJ : (rationalDefiningCoefficientMatrix E).transpose * Matrix.J I A *
      rationalDefiningCoefficientMatrix E = Matrix.J I A)
    (hO : (rationalDefiningCoefficientMatrix E).transpose *
      rationalDefiningCoefficientMatrix E = 1) : Points →* KC := by
  let M := rationalDefiningPointMatrix E
  have hSp (p : Points) : M p ∈ Sp := by
    apply SymplecticGroup.mem_iff'.mpr
    rw [rationalDefiningPointMatrix_eq]
    have h := congrArg (fun X ↦ X.map p.ofConv) hJ
    simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] using h
  have horth (p : Points) : (M p).transpose * M p = 1 := by
    rw [rationalDefiningPointMatrix_eq]
    have h := congrArg (fun X ↦ X.map p.ofConv) hO
    have h1 : (1 : Matrix (I ⊕ I) (I ⊕ I) A).map p.ofConv = (1 : N) :=
      Matrix.map_one _ (map_zero p.ofConv) (map_one p.ofConv)
    simpa only [Matrix.map_mul, Matrix.transpose_map, h1] using h
  exact
    { toFun p := ⟨⟨M p, hSp p⟩, (mem_symplecticComplexCompact_iff _).mpr (horth p)⟩
      map_one' := Subtype.ext (Subtype.ext (map_one M))
      map_mul' p q := Subtype.ext (Subtype.ext (map_mul M p q)) }

theorem rationalSymplecticDefiningPoints_matrix
    (E : RationalRepresentation A₀ ((I ⊕ I) → ℂ))
    (hJ : (rationalDefiningCoefficientMatrix E).transpose * Matrix.J I A *
      rationalDefiningCoefficientMatrix E = Matrix.J I A)
    (hO : (rationalDefiningCoefficientMatrix E).transpose *
      rationalDefiningCoefficientMatrix E = 1) (p : Points) :
    (rationalSymplecticDefiningPoints E hJ hO p).val.val = rationalDefiningPointMatrix E p := rfl

section Concrete

local notation "spR" => LieAlgebra.Symplectic.sp I ℝ
variable [IsSemisimple ℝ (LieAlgebra.Symplectic.sp I ℝ)]

/-- The original compact matrix coordinates are constructed from a
rational defining representation preserving the two forms. The original
adjoint identification is retained explicitly. -/
theorem exists_symplecticCoordinates_of_rationalDefining
    (P : CartanPair A₀ spR) (hθ : ∀ X, (P.theta X).val = -X.val.transpose)
    (E : RationalRepresentation A₀ ((I ⊕ I) → ℂ))
    (hJ : (rationalDefiningCoefficientMatrix E).transpose * Matrix.J I A *
      rationalDefiningCoefficientMatrix E = Matrix.J I A)
    (hO : (rationalDefiningCoefficientMatrix E).transpose *
      rationalDefiningCoefficientMatrix E = 1)
    (hAd : ∀ k X, (symplecticComplexification (atPoint k.ofConv P.adjoint X)).val =
      rationalDefiningPointMatrix E k * (symplecticComplexification X).val *
        rationalDefiningPointMatrix E k⁻¹) :
    ∃ C : SymplecticCartanMatrixCoordinates P I, ∀ k,
      symplecticLeviGroupMatrix (C.points k) =
        symplecticCayleyInverse I * rationalDefiningPointMatrix E k * symplecticCayleyMatrix I := by
  let a := rationalSymplecticDefiningPoints E hJ hO
  have ha (k : Points) : (a k).val.val = rationalDefiningPointMatrix E k := rfl
  have hai (k : Points) : ((a k)⁻¹).val.val = rationalDefiningPointMatrix E k⁻¹ := by
    rw [← map_inv a]
    exact ha k⁻¹
  have hAd' (k : Points) (X : ℂ ⊗[ℝ] spR) :
      (symplecticComplexification (atPoint k.ofConv P.adjoint X)).val =
        (a k).val.val * (symplecticComplexification X).val * ((a k)⁻¹).val.val := by
    rw [ha, hai]
    exact hAd k X
  refine ⟨concreteSymplecticCartanCoordinatesOfDefiningPoints P hθ a hAd', ?_⟩
  intro k
  change symplecticLeviGroupMatrix (symplecticComplexCompactEquiv (a k)) = _
  rw [← symplecticComplexCompactEquiv_conjugation, ha]

end Concrete
end ClassicalFPP.SectionFour
