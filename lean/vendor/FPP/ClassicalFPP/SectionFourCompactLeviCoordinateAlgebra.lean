import ClassicalFPP.SectionFourCompactCoordinateEvaluation

noncomputable section
open Matrix CategoryTheory Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ) (c : Fin r → ℝ)
local notation "H" => coordinateHopfAlgebra ℝ (r + r)

/-- The additional real form has the original signed compact coordinates
on both symplectic halves, including every zero coordinate. -/
def compactLeviSignedForm : Matrix (Fin (r + r)) (Fin (r + r)) ℝ :=
  Matrix.diagonal (fun i ↦ Sum.elim c c (finSumFinEquiv.symm i))

def compactLeviHopfIdeal : TauCeti.HopfIdeal ℝ H :=
  compactSymplecticHopfIdeal r ⊔ bilinearStabilizerHopfIdeal (compactLeviSignedForm r c)

/-- The ORIGINAL compact Levi is defined by simultaneous preservation of
the symplectic, Euclidean and signed diagonal forms, over the real numbers. -/
abbrev compactLeviCoordinateAlgebra : CommHopfAlgCat ℝ :=
  CommHopfAlgCat.quotient H (compactLeviHopfIdeal r c)

local notation "L" => compactLeviCoordinateAlgebra r c

def compactLeviQuotient : H ⟶ L := CommHopfAlgCat.mkQuotient H (compactLeviHopfIdeal r c)

/-- The actual restriction from the original compact group to its closed
compact Levi, as a morphism of the original real Hopf algebras. -/
def compactLeviRestriction : compactSymplecticCoordinateAlgebra r ⟶ L :=
  CommHopfAlgCat.quotientMapOfLe H (le_sup_left :
    compactSymplecticHopfIdeal r ≤ compactLeviHopfIdeal r c)

theorem compactLeviRestriction_surjective : Function.Surjective (compactLeviRestriction r c).hom := by
  intro x
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H (compactLeviHopfIdeal r c) x
  exact ⟨(compactSymplecticQuotient r).hom y,
    CommHopfAlgCat.quotientMapOfLe_mk H (le_sup_left :
      compactSymplecticHopfIdeal r ≤ compactLeviHopfIdeal r c) y⟩

def compactLeviGenericFullMatrix : Matrix (Fin (r + r)) (Fin (r + r)) L :=
  (genericMatrix ℝ (r + r)).map (compactLeviQuotient r c).hom.toAlgHom

def compactLeviGenericMatrix : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) L :=
  toSymplecticBlocks r L (compactLeviGenericFullMatrix r c)

theorem compactLeviGenericMatrix_restriction :
    compactLeviGenericMatrix r c = (compactSymplecticGenericMatrix r).map
      (compactLeviRestriction r c).hom.toAlgHom := by
  ext i j
  exact (CommHopfAlgCat.quotientMapOfLe_mk H (le_sup_left :
    compactSymplecticHopfIdeal r ≤ compactLeviHopfIdeal r c)
    (genericMatrix ℝ (r + r) (finSumFinEquiv i) (finSumFinEquiv j))).symm

theorem compactLeviGenericMatrix_symplectic :
    (compactLeviGenericMatrix r c).transpose * Matrix.J (Fin r) L *
      compactLeviGenericMatrix r c = Matrix.J (Fin r) L := by
  rw [compactLeviGenericMatrix_restriction]
  apply SymplecticGroup.mem_iff'.mp
  exact SymplecticGroup.map_mem
    (SymplecticGroup.mem_iff'.mpr (compactSymplecticGenericMatrix_symplectic r))
    (compactLeviRestriction r c).hom.toAlgHom

theorem compactLeviGenericMatrix_orthogonal :
    (compactLeviGenericMatrix r c).transpose * compactLeviGenericMatrix r c = 1 := by
  let f := (compactLeviRestriction r c).hom.toAlgHom
  have h := congrArg (fun X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r)
      (compactSymplecticCoordinateAlgebra r) ↦ X.map f)
    (compactSymplecticGenericMatrix_orthogonal r)
  have h1 : (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r)
      (compactSymplecticCoordinateAlgebra r)).map f = 1 :=
    Matrix.map_one _ (map_zero f) (map_one f)
  rw [Matrix.map_mul, Matrix.transpose_map, h1] at h
  rw [compactLeviGenericMatrix_restriction]
  exact h

private def compactLeviFromSignedForm :
    bilinearStabilizerCoordinateHopfAlgebra (compactLeviSignedForm r c) ⟶ L :=
  CommHopfAlgCat.quotientMapOfLe H (le_sup_right :
    bilinearStabilizerHopfIdeal (compactLeviSignedForm r c) ≤ compactLeviHopfIdeal r c)

private theorem compactLeviGeneric_from_signedForm :
    compactLeviGenericFullMatrix r c =
      (bilinearStabilizerGenericMatrix (compactLeviSignedForm r c)).map
        (compactLeviFromSignedForm r c).hom.toAlgHom := by
  ext i j
  exact (CommHopfAlgCat.quotientMapOfLe_mk H (le_sup_right :
    bilinearStabilizerHopfIdeal (compactLeviSignedForm r c) ≤ compactLeviHopfIdeal r c)
    (genericMatrix ℝ (r + r) i j)).symm

theorem compactLeviGenericFullMatrix_preserves_signedForm :
    compactLeviGenericFullMatrix r c * (compactLeviSignedForm r c).map (algebraMap ℝ L) *
      (compactLeviGenericFullMatrix r c).transpose =
        (compactLeviSignedForm r c).map (algebraMap ℝ L) := by
  let O := bilinearStabilizerCoordinateHopfAlgebra (compactLeviSignedForm r c)
  let f := (compactLeviFromSignedForm r c).hom.toAlgHom
  have hD : ((compactLeviSignedForm r c).map (algebraMap ℝ O)).map f =
      (compactLeviSignedForm r c).map (algebraMap ℝ L) := by
    ext i j
    exact f.commutes (compactLeviSignedForm r c i j)
  have h := congrArg (fun X : Matrix (Fin (r + r)) (Fin (r + r)) O ↦ X.map f)
    (bilinearStabilizerGenericMatrix_preserves (compactLeviSignedForm r c))
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hD,
    ← compactLeviGeneric_from_signedForm] at h
  exact h

/-- All algebraic points of the ORIGINAL compact Levi are determined by
the original matrix entries, including the inverse determinant coordinate. -/
theorem compactLeviCoordinate_ext {S : Type*} [CommRing S] [Algebra ℝ S]
    {f g : L →ₐ[ℝ] S}
    (h : (compactLeviGenericMatrix r c).map f = (compactLeviGenericMatrix r c).map g) : f = g := by
  let q := (compactLeviQuotient r c).hom.toAlgHom
  rw [compactLeviGenericMatrix, toSymplecticBlocks_map, toSymplecticBlocks_map] at h
  have hfull := (toSymplecticBlocks r S).injective h
  change (genericMatrix ℝ (r + r)).map (f.comp q) =
    (genericMatrix ℝ (r + r)).map (g.comp q) at hfull
  have he : f.comp q = g.comp q := coordinateHopfAlgebra_algHom_ext ℝ (r + r) (by
    intro i j
    have hh := congrArg (fun X : Matrix (Fin (r + r)) (Fin (r + r)) S ↦ X i j) hfull
    simpa only [Matrix.map_apply, genericMatrix_apply] using hh)
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H (compactLeviHopfIdeal r c) x
  exact AlgHom.congr_fun he y

end ClassicalFPP.SectionFour
