import ClassicalFPP.SectionFourCompactCoordinateAlgebra
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints

/-! Evaluation of the compact coordinate algebra at every matrix preserving
both defining forms, over an arbitrary real algebra. -/

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem bilinearFormIdeal_le_ker_eval {n : ℕ}
    {S : Type} [CommRing S] [Algebra ℝ S]
    (J : Matrix (Fin n) (Fin n) ℝ) (g : Matrix.GeneralLinearGroup (Fin n) S)
    (hg : g.val * J.map (algebraMap ℝ S) * g.val.transpose = J.map (algebraMap ℝ S)) :
    (bilinearStabilizerHopfIdeal J).toIdeal ≤
      RingHom.ker (generalLinearToPoint (R := ℝ) n g).ofConv.toRingHom := by
  let q := Ideal.Quotient.mkₐ ℝ (bilinearStabilizerHopfIdeal J).toIdeal
  let ev := bilinearStabilizerEval S J g hg
  let f := (generalLinearToPoint (R := ℝ) n g).ofConv
  have he : ev.comp q = f := by
    apply coordinateHopfAlgebra_algHom_ext ℝ n
    intro i j
    rw [← genericMatrix_apply]
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) S ↦ M i j)
      (map_bilinearStabilizerGenericMatrix_eval S J g hg)
    change ev (q (genericMatrix ℝ n i j)) = g.val i j at h
    change ev (q (genericMatrix ℝ n i j)) = f (genericMatrix ℝ n i j)
    exact h.trans (by simpa only [genericMatrix_apply] using
      (generalLinearToPoint_apply (R := ℝ) n g i j).symm)
  intro x hx
  change f x = 0
  rw [← AlgHom.congr_fun he x]
  change ev (q x) = 0
  have hq : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [hq, map_zero]

variable (r : ℕ) {S : Type} [CommRing S] [Algebra ℝ S]
local notation "Idx" => Fin r ⊕ Fin r

def compactCoordinateFullUnit (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) :
    Matrix.GeneralLinearGroup (Fin (r + r)) S :=
  Units.map (toSymplecticBlocks r S).symm.toMonoidHom
    (Matrix.GeneralLinearGroup.mk'' X (SymplecticGroup.symplectic_det hX))

theorem compactCoordinateFullUnit_blocks (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) :
    toSymplecticBlocks r S (compactCoordinateFullUnit r X hX).val = X :=
  (toSymplecticBlocks r S).apply_symm_apply X

private theorem compactCoordinateFullUnit_symplectic (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) :
    (compactCoordinateFullUnit r X hX).val *
        (symplecticFormMatrix ℝ r).map (algebraMap ℝ S) *
        (compactCoordinateFullUnit r X hX).val.transpose =
      (symplecticFormMatrix ℝ r).map (algebraMap ℝ S) := by
  apply (toSymplecticBlocks_mem_iff ℝ r _).mp
  rw [compactCoordinateFullUnit_blocks]
  exact hX

private theorem compactCoordinateFullUnit_orthogonal (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1) :
    (compactCoordinateFullUnit r X hX).val *
        (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ).map (algebraMap ℝ S) *
        (compactCoordinateFullUnit r X hX).val.transpose =
      (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ).map (algebraMap ℝ S) := by
  have h1 : (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ).map (algebraMap ℝ S) = 1 :=
    Matrix.map_one _ (map_zero (algebraMap ℝ S)) (map_one (algebraMap ℝ S))
  rw [h1, Matrix.mul_one]
  let E := toSymplecticBlocks r S
  have ht : E (compactCoordinateFullUnit r X hX).val.transpose =
      (E (compactCoordinateFullUnit r X hX).val).transpose :=
    (Matrix.transpose_reindex _ _ _).symm
  apply E.injective
  rw [map_mul, ht, compactCoordinateFullUnit_blocks, map_one]
  exact (Matrix.mem_orthogonalGroup_iff _ _).mp
    ((Matrix.mem_orthogonalGroup_iff' _ _).mpr hO)

private theorem compactCoordinateIdeal_le_ker (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1) :
    (compactSymplecticHopfIdeal r).toIdeal ≤ RingHom.ker
      (generalLinearToPoint (R := ℝ) (r + r) (compactCoordinateFullUnit r X hX)).ofConv.toRingHom := by
  rw [compactSymplecticHopfIdeal, TauCeti.HopfIdeal.sup_toIdeal]
  exact sup_le
    (bilinearFormIdeal_le_ker_eval _ _ (compactCoordinateFullUnit_symplectic r X hX))
    (bilinearFormIdeal_le_ker_eval _ _ (compactCoordinateFullUnit_orthogonal r X hX hO))

/-- The simultaneous form equations give an algebra homomorphism from the
actual compact coordinate algebra, including its inverse-determinant coordinate. -/
def compactCoordinateEval (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1) :
    compactSymplecticCoordinateAlgebra r →ₐ[ℝ] S :=
  Ideal.Quotient.liftₐ (compactSymplecticHopfIdeal r).toIdeal
    (generalLinearToPoint (R := ℝ) (r + r) (compactCoordinateFullUnit r X hX)).ofConv
    (fun x hx ↦ compactCoordinateIdeal_le_ker r X hX hO hx)

theorem compactCoordinateEval_matrix (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1) :
    (compactSymplecticGenericMatrix r).map (compactCoordinateEval r X hX hO) = X := by
  rw [compactSymplecticGenericMatrix, toSymplecticBlocks_map]
  apply Eq.trans ?_ (compactCoordinateFullUnit_blocks r X hX)
  apply congrArg (toSymplecticBlocks r S)
  ext i j
  change compactCoordinateEval r X hX hO
      ((compactSymplecticQuotient r).hom (genericMatrix ℝ (r + r) i j)) =
    (compactCoordinateFullUnit r X hX).val i j
  rw [compactSymplecticQuotient, CommHopfAlgCat.mkQuotient_apply,
    compactCoordinateEval, Ideal.Quotient.liftₐ_apply, genericMatrix_apply]
  exact generalLinearToPoint_apply (R := ℝ) (r + r) _ i j

end ClassicalFPP.SectionFour
