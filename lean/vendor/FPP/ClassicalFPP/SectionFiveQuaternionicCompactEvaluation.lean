import ClassicalFPP.SectionFiveQuaternionicCompactAlgebra

/-! Evaluation of the full three-form quotient at every matrix satisfying its equations. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFive

private theorem formIdeal_le_ker {k : ℕ} {S : Type} [CommRing S] [Algebra ℝ S]
    (J : Matrix (Fin k) (Fin k) ℝ) (g : Matrix.GeneralLinearGroup (Fin k) S)
    (hg : g.val * J.map (algebraMap ℝ S) * g.val.transpose = J.map (algebraMap ℝ S)) :
    (bilinearStabilizerHopfIdeal J).toIdeal ≤
      RingHom.ker (generalLinearToPoint (R := ℝ) k g).ofConv.toRingHom := by
  let q := Ideal.Quotient.mkₐ ℝ (bilinearStabilizerHopfIdeal J).toIdeal
  let ev := bilinearStabilizerEval S J g hg
  let f := (generalLinearToPoint (R := ℝ) k g).ofConv
  have he : ev.comp q = f := by
    apply coordinateHopfAlgebra_algHom_ext ℝ k
    intro i j
    rw [← genericMatrix_apply]
    have h := congrArg (fun M : Matrix (Fin k) (Fin k) S ↦ M i j)
      (map_bilinearStabilizerGenericMatrix_eval S J g hg)
    change ev (q (genericMatrix ℝ k i j)) = g.val i j at h
    exact h.trans (by simpa only [genericMatrix_apply] using (generalLinearToPoint_apply (R := ℝ) k g i j).symm)
  intro x hx
  change f x = 0
  rw [← AlgHom.congr_fun he x]
  change ev (q x) = 0
  rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

variable (r : ℕ) {S : Type} [CommRing S] [Algebra ℝ S]
local notation "n" => r + r
local notation "Idx" => Fin n ⊕ Fin n
local notation "H" => coordinateHopfAlgebra ℝ (n + n)
local notation "F" => toSymplecticBlocks n S ((quaternionicCompactExtraForm r).map (algebraMap ℝ S))

private theorem quaternionicIdeal_le_ker (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S) (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) :
    (quaternionicCompactHopfIdeal r).toIdeal ≤ RingHom.ker
      (generalLinearToPoint (R := ℝ) (n + n) (compactCoordinateFullUnit n X hX)).ofConv.toRingHom := by
  let ev := compactCoordinateEval n X hX hO
  let f := (generalLinearToPoint (R := ℝ) (n + n) (compactCoordinateFullUnit n X hX)).ofConv
  have he : ev.comp (compactSymplecticQuotient n).hom.toAlgHom = f := by
    unfold ev compactCoordinateEval compactSymplecticQuotient
    exact Ideal.Quotient.liftₐ_comp _ _ _
  rw [quaternionicCompactHopfIdeal, TauCeti.HopfIdeal.sup_toIdeal]
  refine sup_le ?_ ?_
  · intro x hx
    change f x = 0
    rw [← AlgHom.congr_fun he x]
    change ev ((Ideal.Quotient.mkₐ ℝ (compactSymplecticHopfIdeal n).toIdeal) x) = 0
    rw [show (Ideal.Quotient.mkₐ ℝ (compactSymplecticHopfIdeal n).toIdeal) x = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · apply formIdeal_le_ker
    let E := toSymplecticBlocks n S
    have ht : E (compactCoordinateFullUnit n X hX).val.transpose =
        (E (compactCoordinateFullUnit n X hX).val).transpose :=
      (Matrix.transpose_reindex _ _ _).symm
    apply E.injective
    rw [map_mul, map_mul, ht, compactCoordinateFullUnit_blocks]
    exact hF

def quaternionicCompactEval (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S) (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) : quaternionicCompactCoordinateAlgebra r →ₐ[ℝ] S :=
  Ideal.Quotient.liftₐ (quaternionicCompactHopfIdeal r).toIdeal
    (generalLinearToPoint (R := ℝ) (n + n) (compactCoordinateFullUnit n X hX)).ofConv
    (fun x hx ↦ quaternionicIdeal_le_ker r X hX hO hF hx)

theorem quaternionicCompactEval_full (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S) (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) :
    (quaternionicCompactGenericFullMatrix r).map (quaternionicCompactEval r X hX hO hF) =
      (compactCoordinateFullUnit n X hX).val := by
  ext i j
  change quaternionicCompactEval r X hX hO hF
    ((CommHopfAlgCat.mkQuotient H (quaternionicCompactHopfIdeal r)).hom
      (genericMatrix ℝ (n + n) i j)) = _
  rw [CommHopfAlgCat.mkQuotient_apply, quaternionicCompactEval,
    Ideal.Quotient.liftₐ_apply, genericMatrix_apply]
  exact generalLinearToPoint_apply (R := ℝ) (n + n) _ i j

theorem quaternionicCompactEval_matrix (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S) (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) :
    (quaternionicCompactGenericMatrix r).map (quaternionicCompactEval r X hX hO hF) = X := by
  rw [← quaternionicCompactGenericMatrix_blocks, toSymplecticBlocks_map,
    quaternionicCompactEval_full, compactCoordinateFullUnit_blocks]

end ClassicalFPP.SectionFive
