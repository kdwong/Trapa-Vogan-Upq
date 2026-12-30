import ClassicalFPP.SectionFourCompactCoordinateEvaluation

/-! The compact quaternionic coordinate algebra as a three-form stabilizer. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix CategoryTheory Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear

namespace ClassicalFPP.SectionFive

open ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "n" => r + r
local notation "H" => coordinateHopfAlgebra ℝ (n + n)

/-- The additional alternating form on the realification of C^(2r). -/
def quaternionicCompactExtraForm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  (toSymplecticBlocks n ℝ).symm
    (Matrix.fromBlocks (symplecticFormMatrix ℝ r) 0 0 (-symplecticFormMatrix ℝ r))

theorem quaternionicCompactExtraForm_blocks {S : Type*} [CommRing S] [Algebra ℝ S] :
    toSymplecticBlocks n S ((quaternionicCompactExtraForm r).map (algebraMap ℝ S)) =
      Matrix.fromBlocks ((symplecticFormMatrix ℝ r).map (algebraMap ℝ S)) 0 0
        (-((symplecticFormMatrix ℝ r).map (algebraMap ℝ S))) := by
  rw [← toSymplecticBlocks_map]
  have he : toSymplecticBlocks n ℝ (quaternionicCompactExtraForm r) =
      Matrix.fromBlocks (symplecticFormMatrix ℝ r) 0 0 (-symplecticFormMatrix ℝ r) :=
    (toSymplecticBlocks n ℝ).apply_symm_apply _
  rw [he]
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]

def quaternionicCompactHopfIdeal : TauCeti.HopfIdeal ℝ H :=
  compactSymplecticHopfIdeal n ⊔ bilinearStabilizerHopfIdeal (quaternionicCompactExtraForm r)

abbrev quaternionicCompactCoordinateAlgebra : CommHopfAlgCat ℝ :=
  CommHopfAlgCat.quotient H (quaternionicCompactHopfIdeal r)

local notation "K" => quaternionicCompactCoordinateAlgebra r

def quaternionicCompactRestriction : compactSymplecticCoordinateAlgebra n ⟶ K :=
  CommHopfAlgCat.quotientMapOfLe H (le_sup_left :
    compactSymplecticHopfIdeal n ≤ quaternionicCompactHopfIdeal r)

theorem quaternionicCompactRestriction_surjective :
    Function.Surjective (quaternionicCompactRestriction r).hom :=
  CommHopfAlgCat.quotientMapOfLe_surjective H le_sup_left

def quaternionicCompactGenericFullMatrix : Matrix (Fin (n + n)) (Fin (n + n)) K :=
  (genericMatrix ℝ (n + n)).map
    (CommHopfAlgCat.mkQuotient H (quaternionicCompactHopfIdeal r)).hom.toAlgHom

def quaternionicCompactGenericMatrix : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  (compactSymplecticGenericMatrix n).map (quaternionicCompactRestriction r).hom.toAlgHom

theorem quaternionicCompactGenericFullMatrix_restriction :
    quaternionicCompactGenericFullMatrix r = (compactSymplecticGenericFullMatrix n).map
      (quaternionicCompactRestriction r).hom.toAlgHom := by
  ext i j
  exact (CommHopfAlgCat.quotientMapOfLe_mk H (le_sup_left :
    compactSymplecticHopfIdeal n ≤ quaternionicCompactHopfIdeal r)
    (genericMatrix ℝ (n + n) i j)).symm

theorem quaternionicCompactGenericMatrix_blocks :
    toSymplecticBlocks n K (quaternionicCompactGenericFullMatrix r) =
      quaternionicCompactGenericMatrix r := by
  rw [quaternionicCompactGenericFullMatrix_restriction, ← toSymplecticBlocks_map]
  rfl

theorem quaternionicCompactGenericMatrix_symplectic :
    quaternionicCompactGenericMatrix r ∈ Matrix.symplecticGroup (Fin n) K :=
  SymplecticGroup.map_mem (SymplecticGroup.mem_iff'.mpr (compactSymplecticGenericMatrix_symplectic n))
    (quaternionicCompactRestriction r).hom.toAlgHom

theorem quaternionicCompactGenericMatrix_orthogonal :
    (quaternionicCompactGenericMatrix r).transpose * quaternionicCompactGenericMatrix r = 1 := by
  let f := (quaternionicCompactRestriction r).hom.toAlgHom
  have h := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)
    (compactSymplecticCoordinateAlgebra n) ↦ M.map f) (compactSymplecticGenericMatrix_orthogonal n)
  change ((compactSymplecticGenericMatrix n).map f).transpose *
    (compactSymplecticGenericMatrix n).map f = 1
  simpa only [Matrix.map_mul, Matrix.transpose_map,
    Matrix.map_one _ (map_zero f) (map_one f)] using h

private def quaternionicCompactFromExtraForm :
    bilinearStabilizerCoordinateHopfAlgebra (quaternionicCompactExtraForm r) ⟶ K :=
  CommHopfAlgCat.quotientMapOfLe H (le_sup_right :
    bilinearStabilizerHopfIdeal (quaternionicCompactExtraForm r) ≤ quaternionicCompactHopfIdeal r)

theorem quaternionicCompactGenericFullMatrix_extra :
    quaternionicCompactGenericFullMatrix r * (quaternionicCompactExtraForm r).map (algebraMap ℝ K) *
      (quaternionicCompactGenericFullMatrix r).transpose =
        (quaternionicCompactExtraForm r).map (algebraMap ℝ K) := by
  let f := (quaternionicCompactFromExtraForm r).hom.toAlgHom
  have hm : (bilinearStabilizerGenericMatrix (quaternionicCompactExtraForm r)).map f =
      quaternionicCompactGenericFullMatrix r := by
    ext i j
    exact CommHopfAlgCat.quotientMapOfLe_mk H (le_sup_right :
      bilinearStabilizerHopfIdeal (quaternionicCompactExtraForm r) ≤ quaternionicCompactHopfIdeal r)
      (genericMatrix ℝ (n + n) i j)
  have hf : ((quaternionicCompactExtraForm r).map
      (algebraMap ℝ (bilinearStabilizerCoordinateHopfAlgebra (quaternionicCompactExtraForm r)))).map f =
        (quaternionicCompactExtraForm r).map (algebraMap ℝ K) := by
    ext i j
    exact f.commutes _
  have h := congrArg (fun M : Matrix (Fin (n + n)) (Fin (n + n))
    (bilinearStabilizerCoordinateHopfAlgebra (quaternionicCompactExtraForm r)) ↦ M.map f)
      (bilinearStabilizerGenericMatrix_preserves (quaternionicCompactExtraForm r))
  simpa only [Matrix.map_mul, Matrix.transpose_map, hm, hf] using h

theorem quaternionicCompactCoordinate_ext {S : Type*} [CommRing S] [Algebra ℝ S]
    {f g : K →ₐ[ℝ] S}
    (h : (quaternionicCompactGenericMatrix r).map f = (quaternionicCompactGenericMatrix r).map g) : f = g := by
  have he : f.comp (quaternionicCompactRestriction r).hom.toAlgHom =
      g.comp (quaternionicCompactRestriction r).hom.toAlgHom := by
    apply compactSymplecticCoordinate_ext n
    simpa only [quaternionicCompactGenericMatrix, Matrix.map_map, AlgHom.coe_comp] using h
  ext x
  obtain ⟨y, rfl⟩ := quaternionicCompactRestriction_surjective r x
  exact AlgHom.congr_fun he y

end ClassicalFPP.SectionFive
