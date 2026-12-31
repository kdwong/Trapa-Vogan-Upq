import Upq.Aq.RectangularWeights

/-! # Leading minors as joint highest weight vectors -/

noncomputable section
open Matrix Finset
open scoped Classical
namespace Upq.Aq.Rectangular
open Two
variable {m n k : ℕ}

def minor (hm : k ≤ m) (hn : k ≤ n) : Poly m n :=
  (Matrix.of fun i j : Fin k ↦ MvPolynomial.X (i.castLE hm, j.castLE hn)).det

theorem ev_minor (hm : k ≤ m) (hn : k ≤ n) (X : Mat m n) :
    ev X (minor hm hn) = (X.submatrix (Fin.castLE hm) (Fin.castLE hn)).det := by
  rw [minor,RingHom.map_det]
  congr 1
  ext i j
  simp [ev,RingHom.mapMatrix_apply]

theorem unit_minor (hm : k ≤ m) (hn : k ≤ n) : ev (unit m n) (minor hm hn) = 1 := by
  rw [ev_minor,← Matrix.det_one (n := Fin k) (R := ℂ)]
  congr 1
  ext i j
  simp [unit,Matrix.one_apply,Fin.ext_iff]

private theorem left (hm : k ≤ m) (hn : k ≤ n)
    {L : Mat m m} (h : L.IsLowerTriangular) (X : Mat m n) :
    (L * X).submatrix (Fin.castLE hm) (Fin.castLE hn) =
    L.submatrix (Fin.castLE hm) (Fin.castLE hm) * X.submatrix (Fin.castLE hm) (Fin.castLE hn) := by
  ext i j
  simp only [submatrix_apply,Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hm) _ _ ?_ fun _ ↦ rfl
  intro l hl
  have hle : k ≤ l.val := le_of_not_gt (fun hlt ↦ hl ⟨⟨l.val,hlt⟩,rfl⟩)
  exact mul_eq_zero_of_left (@h (i.castLE hm) l (show i.val < l.val from Nat.lt_of_lt_of_le i.isLt hle)) _

private theorem right (hm : k ≤ m) (hn : k ≤ n)
    {R : Mat n n} (h : R.IsLowerTriangular) (X : Mat m n) :
    (X * Rᵀ).submatrix (Fin.castLE hm) (Fin.castLE hn) =
    X.submatrix (Fin.castLE hm) (Fin.castLE hn) * (R.submatrix (Fin.castLE hn) (Fin.castLE hn))ᵀ := by
  simpa only [transpose_submatrix,transpose_mul,transpose_transpose] using congrArg Matrix.transpose (left hn hm h Xᵀ)

def diagonalPrefix (k : ℕ) (L : Mat m m) :=
  ∏ i, if i.val < k then L i i else 1

private theorem det_leading (hm : k ≤ m) {L : Mat m m} (h : L.IsLowerTriangular) :
    (L.submatrix (Fin.castLE hm) (Fin.castLE hm)).det = diagonalPrefix k L := by
  have hh : (L.submatrix (Fin.castLE hm) (Fin.castLE hm)).IsLowerTriangular := by
    intro i j hij
    exact @h (i.castLE hm) (j.castLE hm) hij
  rw [det_of_isLowerTriangular _ hh]
  unfold diagonalPrefix
  refine Fintype.prod_of_injective _ (Fin.castLE_injective hm) _ _ ?_ ?_
  · exact fun i hi ↦ if_neg fun h ↦ hi ⟨⟨i.val,h⟩,rfl⟩
  exact fun i ↦ (if_pos (show (i.castLE hm).val < k from i.isLt)).symm

theorem minor_transform (hm : k ≤ m) (hn : k ≤ n)
    {L : Mat m m} (hL : L.IsLowerTriangular) {R : Mat n n} (hR : R.IsLowerTriangular)
    (X : Mat m n) : ev (L * X * Rᵀ) (minor hm hn) =
      diagonalPrefix k L * diagonalPrefix k R * ev X (minor hm hn) := by
  rw [ev_minor,ev_minor,right hm hn hR,left hm hn hL,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,det_leading hm hL,det_leading hn hR]
  ring

end Upq.Aq.Rectangular
end
