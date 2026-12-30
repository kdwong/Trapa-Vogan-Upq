import ClassicalFPP.SectionFourCompactLeviCoordinateAlgebra
import ClassicalFPP.SectionSixWeightedUnitary

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups ClassicalFPP.SectionSix

set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]

/-- For an orthogonal matrix, preservation of any bilinear form is exactly
commutation with its defining matrix. The form may be degenerate. -/
theorem orthogonal_preserves_form_iff_commute (X D : Matrix ι ι S)
    (hX : X.transpose * X = 1) : X * D * X.transpose = D ↔ Commute X D := by
  have hXX : X * X.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp ((Matrix.mem_orthogonalGroup_iff' _ _).mpr hX)
  constructor
  · intro h
    change X * D = D * X
    calc
      _ = X * D * (X.transpose * X) := by rw [hX, Matrix.mul_one]
      _ = (X * D * X.transpose) * X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]
  · intro h
    rw [h.eq, Matrix.mul_assoc, hXX, Matrix.mul_one]

theorem compact_symplectic_commute_J (X : Matrix (ι ⊕ ι) (ι ⊕ ι) S)
    (hX : X ∈ Matrix.symplecticGroup ι S) (hO : X.transpose * X = 1) :
    Commute X (Matrix.J ι S) :=
  (orthogonal_preserves_form_iff_commute X (Matrix.J ι S) hO).mp
    (SymplecticGroup.mem_iff.mp hX)

private theorem mul_J_left_injective :
    Function.Injective (fun X : Matrix (ι ⊕ ι) (ι ⊕ ι) S ↦ Matrix.J ι S * X) := by
  intro X Y h
  have he := congrArg (fun A : Matrix (ι ⊕ ι) (ι ⊕ ι) S ↦ (-Matrix.J ι S) * A) h
  simpa only [← Matrix.mul_assoc, Matrix.neg_mul, Matrix.J_squared, neg_neg,
    Matrix.one_mul] using he

variable (r : ℕ) (c : Fin r → ℝ) [Algebra ℝ S]
local notation "Idx" => Fin r ⊕ Fin r
local notation "D" => (doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ S)
local notation "H" => (weightedRotation c).map (algebraMap ℝ S)

theorem compactLeviSignedForm_blocks :
    toSymplecticBlocks r S ((compactLeviSignedForm r c).map (algebraMap ℝ S)) = D := by
  rw [← toSymplecticBlocks_map]
  have hd : toSymplecticBlocks r ℝ (compactLeviSignedForm r c) =
      doubledRealForm (Matrix.diagonal c) := by
    change (Matrix.diagonal (fun i ↦ Sum.elim c c (finSumFinEquiv.symm i))).submatrix
      finSumFinEquiv finSumFinEquiv = _
    rw [Matrix.submatrix_diagonal_equiv]
    have he : (fun i ↦ Sum.elim c c (finSumFinEquiv.symm i)) ∘ finSumFinEquiv = Sum.elim c c := by
      funext i
      rw [Function.comp_apply, finSumFinEquiv.symm_apply_apply]
    rw [he]
    exact (Matrix.fromBlocks_diagonal c c).symm
  rw [hd]

theorem compactLeviRotation_eq_J_form : Matrix.J (Fin r) S * D = H := by
  have hD : D = Matrix.fromBlocks (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i))) 0 0
      (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i))) := by
    simp [doubledRealForm, Matrix.fromBlocks_map]
  have hH : H = Matrix.fromBlocks 0 (-Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i)))
      (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i))) 0 := by
    simp [weightedRotation, Matrix.fromBlocks_map]
  rw [hD, hH]
  change Matrix.fromBlocks 0 (-1) 1 0 * _ = _
  rw [Matrix.fromBlocks_multiply]
  simp

/-- The third original form equation is precisely the original rotation
centralizer equation, over every real commutative coefficient algebra. -/
theorem compact_preserves_signedForm_iff_commute_rotation (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1) :
    X * D * X.transpose = D ↔ Commute X H := by
  rw [orthogonal_preserves_form_iff_commute X D hO]
  have hJ := compact_symplectic_commute_J X hX hO
  constructor
  · intro hD
    rw [← compactLeviRotation_eq_J_form r c]
    exact hJ.mul_right hD
  · intro hH
    apply mul_J_left_injective (ι := Fin r) (S := S)
    change Matrix.J (Fin r) S * (X * D) = Matrix.J (Fin r) S * (D * X)
    calc
      _ = X * (Matrix.J (Fin r) S * D) := by rw [← Matrix.mul_assoc, hJ.eq.symm]; simp only [Matrix.mul_assoc]
      _ = (Matrix.J (Fin r) S * D) * X := by
        rw [compactLeviRotation_eq_J_form r c]
        exact hH.eq
      _ = _ := Matrix.mul_assoc _ _ _

theorem compactLeviGenericMatrix_preserves_blockForm :
    let L := compactLeviCoordinateAlgebra r c
    compactLeviGenericMatrix r c *
        (doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ L) *
        (compactLeviGenericMatrix r c).transpose =
      (doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ L) := by
  let L := compactLeviCoordinateAlgebra r c
  let e := toSymplecticBlocks r L
  have ht (X : Matrix (Fin (r + r)) (Fin (r + r)) L) : e X.transpose = (e X).transpose :=
    (Matrix.transpose_reindex _ _ _).symm
  have h := congrArg e (compactLeviGenericFullMatrix_preserves_signedForm r c)
  rw [map_mul, map_mul, ht, compactLeviSignedForm_blocks] at h
  exact h

theorem compactLeviGenericMatrix_commute_signedForm :
    Commute (compactLeviGenericMatrix r c)
      ((doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ (compactLeviCoordinateAlgebra r c))) :=
  (orthogonal_preserves_form_iff_commute _ _ (compactLeviGenericMatrix_orthogonal r c)).mp
    (compactLeviGenericMatrix_preserves_blockForm r c)

theorem compactLeviGenericMatrix_commute_rotation :
    Commute (compactLeviGenericMatrix r c)
      ((weightedRotation c).map (algebraMap ℝ (compactLeviCoordinateAlgebra r c))) :=
  (compact_preserves_signedForm_iff_commute_rotation r c _
    (SymplecticGroup.mem_iff'.mpr (compactLeviGenericMatrix_symplectic r c))
    (compactLeviGenericMatrix_orthogonal r c)).mp
      (compactLeviGenericMatrix_preserves_blockForm r c)

/-- The defining matrix preserves each signed-content space already over
the real coordinate algebra. In particular it preserves every union of
signed-content spaces before complexification. -/
theorem compactLeviGenericMatrix_entry_eq_zero (i j : Idx)
    (hij : Sum.elim c c i ≠ Sum.elim c c j) :
    compactLeviGenericMatrix r c i j = 0 := by
  let L := compactLeviCoordinateAlgebra r c
  let s : Idx → ℝ := Sum.elim c c
  let e := algebraMap ℝ L
  have hD : ((doubledRealForm (Matrix.diagonal c)).map e) = Matrix.diagonal (e ∘ s) := by
    ext (i | i) (j | j) <;> simp [doubledRealForm, s, Matrix.diagonal_apply] <;>
      split_ifs <;> simp [map_zero]
  have h := (compactLeviGenericMatrix_commute_signedForm r c).eq
  rw [hD] at h
  let A := compactLeviGenericMatrix r c
  have he := congrArg (fun M : Matrix Idx Idx L ↦ M i j) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply] at he
  have hz : e (s j - s i) * A i j = 0 := by
    rw [map_sub, sub_mul]
    exact sub_eq_zero.mpr ((mul_comm _ _).trans he)
  have hu : IsUnit (e (s j - s i)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hij))).map e
  exact (hu.mul_right_eq_zero).mp hz

end ClassicalFPP.SectionFour
