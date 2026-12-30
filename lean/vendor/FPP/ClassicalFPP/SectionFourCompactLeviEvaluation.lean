import ClassicalFPP.SectionFourCompactLeviCentralizer

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem compactLeviBilinearIdeal_le_ker {n : ℕ}
    {S : Type} [CommRing S] [Algebra ℝ S]
    (D : Matrix (Fin n) (Fin n) ℝ) (g : Matrix.GeneralLinearGroup (Fin n) S)
    (hg : g.val * D.map (algebraMap ℝ S) * g.val.transpose = D.map (algebraMap ℝ S)) :
    (bilinearStabilizerHopfIdeal D).toIdeal ≤
      RingHom.ker (generalLinearToPoint (R := ℝ) n g).ofConv.toRingHom := by
  let q := Ideal.Quotient.mkₐ ℝ (bilinearStabilizerHopfIdeal D).toIdeal
  let ev := bilinearStabilizerEval S D g hg
  let f := (generalLinearToPoint (R := ℝ) n g).ofConv
  have he : ev.comp q = f := by
    apply coordinateHopfAlgebra_algHom_ext ℝ n
    intro i j
    rw [← genericMatrix_apply]
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) S ↦ M i j)
      (map_bilinearStabilizerGenericMatrix_eval S D g hg)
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

variable (r : ℕ) (c : Fin r → ℝ) {S : Type} [CommRing S] [Algebra ℝ S]
local notation "Idx" => Fin r ⊕ Fin r

private theorem compactLeviFullUnit_preserves (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1)
    (hH : Commute X ((ClassicalFPP.SectionSix.weightedRotation c).map (algebraMap ℝ S))) :
    (compactCoordinateFullUnit r X hX).val * (compactLeviSignedForm r c).map (algebraMap ℝ S) *
      (compactCoordinateFullUnit r X hX).val.transpose =
        (compactLeviSignedForm r c).map (algebraMap ℝ S) := by
  let e := toSymplecticBlocks r S
  have ht (A : Matrix (Fin (r + r)) (Fin (r + r)) S) : e A.transpose = (e A).transpose :=
    (Matrix.transpose_reindex _ _ _).symm
  apply e.injective
  rw [map_mul, map_mul, ht, compactCoordinateFullUnit_blocks, compactLeviSignedForm_blocks]
  exact (compact_preserves_signedForm_iff_commute_rotation r c X hX hO).mpr hH

private theorem compactLeviIdeal_le_ker (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1)
    (hH : Commute X ((ClassicalFPP.SectionSix.weightedRotation c).map (algebraMap ℝ S))) :
    (compactLeviHopfIdeal r c).toIdeal ≤ RingHom.ker
      (generalLinearToPoint (R := ℝ) (r + r) (compactCoordinateFullUnit r X hX)).ofConv.toRingHom := by
  let f := (generalLinearToPoint (R := ℝ) (r + r) (compactCoordinateFullUnit r X hX)).ofConv
  let q := (compactSymplecticQuotient r).hom.toAlgHom
  let ev := compactCoordinateEval r X hX hO
  have hm : (compactSymplecticGenericFullMatrix r).map ev =
      (compactCoordinateFullUnit r X hX).val := by
    apply (toSymplecticBlocks r S).injective
    rw [← toSymplecticBlocks_map, compactCoordinateFullUnit_blocks]
    exact compactCoordinateEval_matrix r X hX hO
  have he : ev.comp q = f := by
    apply coordinateHopfAlgebra_algHom_ext ℝ (r + r)
    intro i j
    rw [← genericMatrix_apply]
    have h := congrArg (fun M : Matrix (Fin (r + r)) (Fin (r + r)) S ↦ M i j) hm
    change ev (q (genericMatrix ℝ (r + r) i j)) =
      (compactCoordinateFullUnit r X hX).val i j at h
    change ev (q (genericMatrix ℝ (r + r) i j)) = f (genericMatrix ℝ (r + r) i j)
    exact h.trans (by simpa only [genericMatrix_apply] using
      (generalLinearToPoint_apply (R := ℝ) (r + r) (compactCoordinateFullUnit r X hX) i j).symm)
  have hk : (compactSymplecticHopfIdeal r).toIdeal ≤ RingHom.ker f.toRingHom := by
    intro x hx
    change f x = 0
    rw [← AlgHom.congr_fun he x]
    change ev (q x) = 0
    have hq : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [hq, map_zero]
  rw [compactLeviHopfIdeal, TauCeti.HopfIdeal.sup_toIdeal]
  exact sup_le hk (compactLeviBilinearIdeal_le_ker (compactLeviSignedForm r c)
    (compactCoordinateFullUnit r X hX) (compactLeviFullUnit_preserves r c X hX hO hH))

/-- Every original compact symplectic matrix centralizing the original
rotation gives a point of the ACTUAL real compact Levi coordinate algebra. -/
def compactLeviCoordinateEval (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1)
    (hH : Commute X ((ClassicalFPP.SectionSix.weightedRotation c).map (algebraMap ℝ S))) :
    compactLeviCoordinateAlgebra r c →ₐ[ℝ] S :=
  Ideal.Quotient.liftₐ (compactLeviHopfIdeal r c).toIdeal
    (generalLinearToPoint (R := ℝ) (r + r) (compactCoordinateFullUnit r X hX)).ofConv
    (fun x hx ↦ compactLeviIdeal_le_ker r c X hX hO hH hx)

theorem compactLeviCoordinateEval_matrix (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1)
    (hH : Commute X ((ClassicalFPP.SectionSix.weightedRotation c).map (algebraMap ℝ S))) :
    (compactLeviGenericMatrix r c).map (compactLeviCoordinateEval r c X hX hO hH) = X := by
  rw [compactLeviGenericMatrix, toSymplecticBlocks_map]
  apply Eq.trans ?_ (compactCoordinateFullUnit_blocks r X hX)
  apply congrArg (toSymplecticBlocks r S)
  ext i j
  change compactLeviCoordinateEval r c X hX hO hH
      ((compactLeviQuotient r c).hom (genericMatrix ℝ (r + r) i j)) =
    (compactCoordinateFullUnit r X hX).val i j
  rw [compactLeviQuotient, CommHopfAlgCat.mkQuotient_apply,
    compactLeviCoordinateEval, Ideal.Quotient.liftₐ_apply, genericMatrix_apply]
  exact generalLinearToPoint_apply (R := ℝ) (r + r) _ i j

theorem compactLeviCoordinateEval_restriction (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) (hO : X.transpose * X = 1)
    (hH : Commute X ((ClassicalFPP.SectionSix.weightedRotation c).map (algebraMap ℝ S))) :
    (compactLeviCoordinateEval r c X hX hO hH).comp (compactLeviRestriction r c).hom.toAlgHom =
      compactCoordinateEval r X hX hO := by
  apply compactSymplecticCoordinate_ext r
  ext i j
  have hnew := congrArg (fun M : Matrix Idx Idx S ↦ M i j)
    (compactLeviCoordinateEval_matrix r c X hX hO hH)
  have hold := congrArg (fun M : Matrix Idx Idx S ↦ M i j)
    (compactCoordinateEval_matrix r X hX hO)
  have hres := congrArg (fun M : Matrix Idx Idx (compactLeviCoordinateAlgebra r c) ↦ M i j)
    (compactLeviGenericMatrix_restriction r c)
  change compactLeviCoordinateEval r c X hX hO hH
    ((compactLeviRestriction r c).hom (compactSymplecticGenericMatrix r i j)) =
      compactCoordinateEval r X hX hO (compactSymplecticGenericMatrix r i j)
  change compactLeviCoordinateEval r c X hX hO hH (compactLeviGenericMatrix r c i j) = X i j at hnew
  rw [hres] at hnew
  exact hnew.trans hold.symm

end ClassicalFPP.SectionFour
