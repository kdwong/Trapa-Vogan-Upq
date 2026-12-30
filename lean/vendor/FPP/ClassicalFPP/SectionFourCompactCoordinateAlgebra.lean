import ClassicalFPP.SectionFourSymplecticCompactGroup
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticAffineChart

/-! The original compact symplectic coordinate Hopf algebra, defined by
simultaneous preservation of the symplectic and Euclidean forms. -/

noncomputable section
open Matrix CategoryTheory Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "H" => coordinateHopfAlgebra ℝ (r + r)

def compactSymplecticHopfIdeal : TauCeti.HopfIdeal ℝ H :=
  bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ r) ⊔
    bilinearStabilizerHopfIdeal (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ)

/-- The coordinate algebra of Sp(2r) intersect O(2r), over the real
numbers. Its two defining form ideals are imposed simultaneously. -/
abbrev compactSymplecticCoordinateAlgebra : CommHopfAlgCat ℝ :=
  CommHopfAlgCat.quotient H (compactSymplecticHopfIdeal r)

local notation "K" => compactSymplecticCoordinateAlgebra r

def compactSymplecticQuotient : H ⟶ K := CommHopfAlgCat.mkQuotient H (compactSymplecticHopfIdeal r)

def compactSymplecticGenericFullMatrix : Matrix (Fin (r + r)) (Fin (r + r)) K :=
  (genericMatrix ℝ (r + r)).map (compactSymplecticQuotient r).hom.toAlgHom

def compactSymplecticGenericMatrix : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K :=
  toSymplecticBlocks r K (compactSymplecticGenericFullMatrix r)

private def compactFromSymplectic : symplecticCoordinateAlgebra ℝ r ⟶ K :=
  CommHopfAlgCat.quotientMapOfLe H
    (le_sup_left : bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ r) ≤
      compactSymplecticHopfIdeal r)

private def compactFromOrthogonal :
    bilinearStabilizerCoordinateHopfAlgebra
      (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) ⟶ K :=
  CommHopfAlgCat.quotientMapOfLe H
    (le_sup_right : bilinearStabilizerHopfIdeal
      (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) ≤ compactSymplecticHopfIdeal r)

private theorem compactGeneric_from_symplectic :
    compactSymplecticGenericMatrix r =
      (symplecticGenericBlockMatrix ℝ r).map (compactFromSymplectic r).hom.toAlgHom := by
  ext i j
  exact (CommHopfAlgCat.quotientMapOfLe_mk H
    (le_sup_left : bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ r) ≤
      compactSymplecticHopfIdeal r)
    (genericMatrix ℝ (r + r) (finSumFinEquiv i) (finSumFinEquiv j))).symm

private theorem compactGeneric_from_orthogonal :
    compactSymplecticGenericFullMatrix r =
      (bilinearStabilizerGenericMatrix
        (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ)).map
          (compactFromOrthogonal r).hom.toAlgHom := by
  ext i j
  exact (CommHopfAlgCat.quotientMapOfLe_mk H
    (le_sup_right : bilinearStabilizerHopfIdeal
      (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) ≤ compactSymplecticHopfIdeal r)
    (genericMatrix ℝ (r + r) i j)).symm

theorem compactSymplecticGenericMatrix_symplectic :
    (compactSymplecticGenericMatrix r).transpose * Matrix.J (Fin r) K *
      compactSymplecticGenericMatrix r = Matrix.J (Fin r) K := by
  apply SymplecticGroup.mem_iff'.mp
  rw [compactGeneric_from_symplectic]
  exact SymplecticGroup.map_mem (symplecticGenericBlockMatrix_mem ℝ r)
    (compactFromSymplectic r).hom.toAlgHom

theorem compactSymplecticGenericMatrix_orthogonal :
    (compactSymplecticGenericMatrix r).transpose * compactSymplecticGenericMatrix r = 1 := by
  let O := bilinearStabilizerCoordinateHopfAlgebra
    (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ)
  let Y := bilinearStabilizerGenericMatrix
    (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ)
  let f := (compactFromOrthogonal r).hom.toAlgHom
  have hI : (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ).map (algebraMap ℝ O) = 1 :=
    Matrix.map_one _ (map_zero (algebraMap ℝ O)) (map_one (algebraMap ℝ O))
  have hY : Y * Y.transpose = 1 := by
    have h := bilinearStabilizerGenericMatrix_preserves
      (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ)
    change Y * (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ).map (algebraMap ℝ O) *
      Y.transpose = (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ).map (algebraMap ℝ O) at h
    rw [hI, Matrix.mul_one] at h
    exact h
  have h1 : (1 : Matrix (Fin (r + r)) (Fin (r + r)) O).map f = 1 :=
    Matrix.map_one _ (map_zero f) (map_one f)
  have hfull : compactSymplecticGenericFullMatrix r *
      (compactSymplecticGenericFullMatrix r).transpose = 1 := by
    have h := congrArg (fun Z : Matrix (Fin (r + r)) (Fin (r + r)) O ↦ Z.map f) hY
    rw [Matrix.map_mul, Matrix.transpose_map, h1] at h
    rwa [← compactGeneric_from_orthogonal] at h
  let e := toSymplecticBlocks r K
  have ht : e (compactSymplecticGenericFullMatrix r).transpose =
      (e (compactSymplecticGenericFullMatrix r)).transpose :=
    (Matrix.transpose_reindex _ _ _).symm
  have h := congrArg e hfull
  rw [map_mul, ht, map_one] at h
  exact (Matrix.mem_orthogonalGroup_iff' _ _).mp
    ((Matrix.mem_orthogonalGroup_iff _ _).mpr h)

theorem compactSymplecticGenericMatrix_comul (i j : Fin r ⊕ Fin r) :
    Coalgebra.comul (R := ℝ) (compactSymplecticGenericMatrix r i j) =
      ∑ l, compactSymplecticGenericMatrix r i l ⊗ₜ[ℝ] compactSymplecticGenericMatrix r l j := by
  let q := (compactSymplecticQuotient r).hom
  have h (a b : Fin (r + r)) :
      Coalgebra.comul (R := ℝ) (q (genericMatrix ℝ (r + r) a b)) =
        ∑ l, q (genericMatrix ℝ (r + r) a l) ⊗ₜ[ℝ] q (genericMatrix ℝ (r + r) l b) := by
    rw [← CoalgHomClass.map_comp_comul_apply q]
    simp only [genericMatrix_apply, coordinateHopfAlgebra_comul_X,
      map_sum, TensorProduct.map_tmul]
    rfl
  change Coalgebra.comul (R := ℝ)
    (q (genericMatrix ℝ (r + r) (finSumFinEquiv i) (finSumFinEquiv j))) = _
  rw [h]
  exact (Equiv.sum_comp finSumFinEquiv
    (fun l ↦ q (genericMatrix ℝ (r + r) (finSumFinEquiv i) l) ⊗ₜ[ℝ]
      q (genericMatrix ℝ (r + r) l (finSumFinEquiv j)))).symm

theorem compactSymplecticGenericMatrix_counit (i j : Fin r ⊕ Fin r) :
    Coalgebra.counit (R := ℝ) (compactSymplecticGenericMatrix r i j) =
      if i = j then 1 else 0 := by
  change Coalgebra.counit (R := ℝ) ((compactSymplecticQuotient r).hom
    (genericMatrix ℝ (r + r) (finSumFinEquiv i) (finSumFinEquiv j))) = _
  rw [CoalgHomClass.counit_comp_apply]
  have h := congrArg (fun Z : Matrix (Fin (r + r)) (Fin (r + r)) ℝ ↦
    Z (finSumFinEquiv i) (finSumFinEquiv j)) (map_counit_genericMatrix ℝ (r + r))
  simpa only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.one_apply,
    finSumFinEquiv.injective.eq_iff] using h

/-- The original universal compact matrix determines every algebraic
point, including the inverse-determinant coordinate inherited from GL. -/
theorem compactSymplecticCoordinate_ext
    {D : Type*} [CommRing D] [Algebra ℝ D]
    {f g : K →ₐ[ℝ] D}
    (h : (compactSymplecticGenericMatrix r).map f =
      (compactSymplecticGenericMatrix r).map g) : f = g := by
  let q := (compactSymplecticQuotient r).hom.toAlgHom
  rw [compactSymplecticGenericMatrix, toSymplecticBlocks_map, toSymplecticBlocks_map] at h
  have hfull := (toSymplecticBlocks r D).injective h
  change (genericMatrix ℝ (r + r)).map (f.comp q) =
    (genericMatrix ℝ (r + r)).map (g.comp q) at hfull
  have he : f.comp q = g.comp q := coordinateHopfAlgebra_algHom_ext ℝ (r + r) (by
    intro i j
    have hh := congrArg (fun M : Matrix (Fin (r + r)) (Fin (r + r)) D ↦ M i j) hfull
    simpa only [Matrix.map_apply, genericMatrix_apply] using hh)
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H (compactSymplecticHopfIdeal r) x
  exact AlgHom.congr_fun he y

end ClassicalFPP.SectionFour
