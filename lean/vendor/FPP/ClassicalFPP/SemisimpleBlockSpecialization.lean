import ClassicalFPP.SemisimpleTangentCharacters
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.MvPolynomial

noncomputable section

open Filter Matrix TauCeti.Comodule WithConv
open scoped Topology

namespace ClassicalFPP.RationalComodule

open TauCeti.GeneralLinear

universe u

variable {B V : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V] {n : ℕ}

/-- The coefficient matrix evaluated at a complex point. -/
abbrev pointMatrix (b : Module.Basis (Fin n) ℂ V) (p : B →ₐ[ℂ] ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (coefficientMatrix (C := B) b).map p

theorem pointMatrix_toMatrix (b : Module.Basis (Fin n) ℂ V) (p : B →ₐ[ℂ] ℂ) :
    pointMatrix b p = LinearMap.toMatrix b b (atPoint p inferInstance) := by
  ext i j
  change p (coefficientMatrix (C := B) b i j) = _
  rw [coefficientMatrix_apply, LinearMap.toMatrix_apply,
    matrixCoefficient_atPoint _ (toConv p)] <;> rfl

theorem pointMatrix_mul (b : Module.Basis (Fin n) ℂ V)
    (p q : WithConv (B →ₐ[ℂ] ℂ)) :
    pointMatrix b (p * q).ofConv = pointMatrix b p.ofConv * pointMatrix b q.ofConv := by
  simp only [pointMatrix_toMatrix]
  have h : atPoint (p * q).ofConv (inferInstance : TauCeti.Comodule ℂ B V) =
      atPoint p.ofConv inferInstance * atPoint q.ofConv inferInstance := by
    ext x
    exact atPoint_convMul _ p q x
  rw [h, Module.End.mul_eq_comp, LinearMap.toMatrix_comp b b b]

theorem pointMatrix_one (b : Module.Basis (Fin n) ℂ V) :
    pointMatrix b (1 : WithConv (B →ₐ[ℂ] ℂ)).ofConv = 1 := by
  rw [pointMatrix_toMatrix]
  have h : atPoint (1 : WithConv (B →ₐ[ℂ] ℂ)).ofConv
      (inferInstance : TauCeti.Comodule ℂ B V) = 1 := by
    ext v
    exact atPoint_convOne _ v
  rw [h, LinearMap.toMatrix_one]

/-- In a faithful finite matrix realization, a point is determined by its matrix. -/
theorem pointMatrix_injective_of_coordinate_surjective
    (b : Module.Basis (Fin n) ℂ V)
    (hb : Function.Surjective (coordinateBialgHom (H := B) b)) :
    Function.Injective (pointMatrix (B := B) b) := by
  intro p q hpq
  let f := (coordinateBialgHom (H := B) b).toAlgHom
  have he : p.comp f = q.comp f := by
    apply coordinateHopfAlgebra_algHom_ext ℂ n
    intro i j
    have h := coordinateBialgHom_X (H := B) b i j
    exact (congrArg (fun x : B ↦ p x) h).trans
      ((congrFun (congrFun hpq i) j).trans (congrArg (fun x : B ↦ q x) h).symm)
  ext a
  obtain ⟨x, rfl⟩ := hb a
  exact AlgHom.congr_fun he x

/-- Finitely many complex weights can be ordered by the real parts
of one common scalar multiple, with equal real parts only for equal weights. -/
theorem exists_separating_realPart (w : Fin n → ℂ) :
    ∃ z : ℂ, ∀ i j, (z * w i).re = (z * w j).re → w i = w j := by
  let f (ij : Fin n × Fin n) := (w ij.1 - w ij.2).im / (w ij.1 - w ij.2).re
  obtain ⟨r, hr⟩ := (Set.finite_range f).exists_notMem
  refine ⟨(r : ℂ) + Complex.I, fun i j hij ↦ ?_⟩
  let a := w i - w j
  have ha : (((r : ℂ) + Complex.I) * a).re = 0 := by
    change (((r : ℂ) + Complex.I) * (w i - w j)).re = 0
    rw [mul_sub, Complex.sub_re, hij, sub_self]
  have he : r * a.re = a.im := by
    apply sub_eq_zero.mp
    simpa only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, zero_add, one_mul] using ha
  by_cases h : a.re = 0
  · have hz : a.im = 0 := by simpa only [h, mul_zero] using he.symm
    exact sub_eq_zero.mp (Complex.ext (h.trans Complex.zero_re.symm) (hz.trans Complex.zero_im.symm))
  · exact (hr ⟨(i, j), (div_eq_iff h).mpr he.symm⟩).elim

/-- An invertible limit of point matrices of a faithful rational
representation is again a point matrix of that group. -/
theorem exists_point_of_tendsto_matrix_of_coordinate_surjective
    (b : Module.Basis (Fin n) ℂ V)
    (hb : Function.Surjective (coordinateBialgHom (H := B) b))
    {ι : Type*} (l : Filter ι) [l.NeBot] (p : ι → B →ₐ[ℂ] ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsUnit M.det) (hlim : Tendsto (fun s ↦ pointMatrix b (p s)) l (𝓝 M)) :
    ∃ q : B →ₐ[ℂ] ℂ, pointMatrix b q = M := by
  let X := coordinateHopfAlgebra ℂ n
  let f := (coordinateBialgHom (H := B) b).toAlgHom
  let m := Matrix.GeneralLinearGroup.mk'' M hM
  let e := coordinateHopfAlgebraAlgEquiv ℂ n
  let g := (generalLinearToPoint (R := ℂ) n m).ofConv
  have hg : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro z hz
    change f z = 0 at hz
    let Δ := (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (S := CoordinateRing ℂ n) Δ (e.symm z)
    have hΔ : e (coordinateRingMap ℂ n Δ) = (genericMatrix ℂ n).det := by
      change e.toAlgHom ((coordinateRingMap ℂ n) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det) = _
      rw [AlgHom.map_det, AlgHom.map_det] <;> rfl
    have hnum : z * (genericMatrix ℂ n).det ^ k = e (coordinateRingMap ℂ n a) := by
      have he := congrArg e ha
      simpa only [map_mul, map_pow, AlgEquiv.apply_symm_apply, ← coordinateRingMap_apply,
        hΔ] using he
    have hvalue (s : ι) :
        (p s) (f (e (coordinateRingMap ℂ n a))) =
        MvPolynomial.eval (fun ij : Fin n × Fin n ↦ pointMatrix b (p s) ij.1 ij.2) a := by
      let u := pointToGeneralLinear n (toConv ((p s).comp f))
      have hu : (u : Matrix (Fin n) (Fin n) ℂ) = pointMatrix b (p s) := by
        ext i j
        rw [pointToGeneralLinear_apply]
        exact congrArg (p s) (coordinateBialgHom_X b i j)
      have hh := generalLinearToPoint_coordinateRingMap (R := ℂ) n u a
      rw [generalLinearToPoint_pointToGeneralLinear] at hh
      simpa only [WithConv.ofConv_toConv, AlgHom.comp_apply, hu,
        MvPolynomial.aeval_eq_eval] using hh
    have hzfun : ∀ s : ι,
        MvPolynomial.eval (fun ij : Fin n × Fin n ↦ pointMatrix b (p s) ij.1 ij.2) a = 0 := by
      intro s
      rw [← hvalue, ← hnum, map_mul, hz, zero_mul, map_zero]
    have hentry : Tendsto (fun s (ij : Fin n × Fin n) ↦ pointMatrix b (p s) ij.1 ij.2)
        l (𝓝 (fun ij ↦ M ij.1 ij.2)) :=
      tendsto_pi_nhds.mpr fun ij ↦ by
        have hc : Continuous (fun N : Matrix (Fin n) (Fin n) ℂ ↦ N ij.1 ij.2) :=
          (continuous_apply ij.2).comp (continuous_apply ij.1)
        exact (hc.continuousAt : ContinuousAt _ M).tendsto.comp hlim
    have hzero : MvPolynomial.eval (fun ij : Fin n × Fin n ↦ M ij.1 ij.2) a = 0 :=
      tendsto_nhds_unique ((MvPolynomial.continuous_eval a).continuousAt.tendsto.comp hentry)
        (by simpa only [Function.comp_def, hzfun] using tendsto_const_nhds)
    have hgn : g (e (coordinateRingMap ℂ n a)) = 0 := by
      rw [generalLinearToPoint_coordinateRingMap]
      exact hzero
    have hm : g (genericMatrix ℂ n).det ≠ 0 := by
      rw [generalLinearToPoint_det]
      exact hM.ne_zero
    have h := congrArg g hnum
    rw [map_mul, map_pow, hgn] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero k hm)
  have hf : Function.Surjective f := hb
  let q := f.liftOfSurjective hf g hg
  refine ⟨q, ?_⟩
  ext i j
  change q (coefficientMatrix (C := B) b i j) = M i j
  rw [← coordinateBialgHom_X b i j]
  change q (f (genericMatrix ℂ n i j)) = M i j
  exact (AlgHom.liftOfSurjective_apply f hf g hg _).trans
    (generalLinearToPoint_apply (R := ℂ) n m i j)

private theorem pointMatrix_exponential_diagonal
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (hD : (⨆ a : ℂ, Module.End.eigenspace D.val.toLinearMap a) = ⊤)
    (b : Module.Basis (Fin n) ℂ V) (w : Fin n → ℂ)
    (hw : ∀ j, lieAction V D (b j) = w j • b j) (s : ℂ) :
    pointMatrix b (semisimpleTangentExponential D hD s) =
      Matrix.diagonal (fun i ↦ Complex.exp (s * w i)) := by
  rw [pointMatrix_toMatrix]
  ext i j
  rw [LinearMap.toMatrix_apply, atPoint_semisimpleTangentExponential D hD s (w j) (hw j),
    map_smul, b.repr_self]
  by_cases hij : i = j
  · subst i
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, hij, Ne.symm hij]

private theorem tendsto_complex_exp_mul_of_negative_realPart (z : ℂ) (hz : z.re < 0) :
    Tendsto (fun s : ℝ ↦ Complex.exp ((s : ℂ) * z)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hz)

/-- Commutation with the differentiated operator is block diagonality
for the decomposition into its eigenspaces. -/
theorem point_commutes_with_tangent_iff_blockDiagonal
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (b : Module.Basis (Fin n) ℂ V) (w : Fin n → ℂ)
    (hw : ∀ j, lieAction V D (b j) = w j • b j) (p : B →ₐ[ℂ] ℂ) :
    Commute (atPoint p inferInstance) (lieAction V D) ↔
      ∀ i j, w i ≠ w j → pointMatrix b p i j = 0 := by
  let e := LinearMap.toMatrixAlgEquiv b
  have he : e (lieAction V D) = Matrix.diagonal w := by
    ext i j
    change (LinearMap.toMatrix b b (lieAction V D)) i j = _
    rw [LinearMap.toMatrix_apply, hw j, map_smul, b.repr_self]
    by_cases hij : i = j
    · subst i
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, hij, Ne.symm hij]
  have hp : e (atPoint p inferInstance) = pointMatrix b p :=
    (pointMatrix_toMatrix b p).symm
  constructor
  · intro h i j hij
    have hh := congrArg e h.eq
    rw [map_mul, map_mul, hp, he] at hh
    have heq := congrFun (congrFun hh i) j
    rw [mul_diagonal, diagonal_mul] at heq
    have hz : pointMatrix b p i j * (w j - w i) = 0 := by
      rw [mul_sub, mul_comm (pointMatrix b p i j) (w i), heq, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hij.symm)
  · intro h
    apply e.injective
    rw [map_mul, map_mul, hp, he]
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : w i = w j
    · rw [hij, mul_comm]
    · rw [h i j hij, zero_mul, mul_zero]

/-- In the weight basis of a faithful rational representation,
conjugation by the exponential of a semisimple tangent specializes
a block triangular point to its block diagonal part. -/
theorem exists_point_blockDiagonalPart_of_semisimple
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (hD : (⨆ a : ℂ, Module.End.eigenspace D.val.toLinearMap a) = ⊤)
    (b : Module.Basis (Fin n) ℂ V) (w : Fin n → ℂ)
    (hw : ∀ j, lieAction V D (b j) = w j • b j)
    (hb : Function.Surjective (coordinateBialgHom (H := B) b))
    (z : ℂ) (hz : ∀ i j, (z * w i).re = (z * w j).re → w i = w j)
    (p : B →ₐ[ℂ] ℂ)
    (htri : ∀ i j, (z * w j).re < (z * w i).re → pointMatrix b p i j = 0) :
    ∃ q : B →ₐ[ℂ] ℂ, ∀ i j, pointMatrix b q i j =
      if w i = w j then pointMatrix b p i j else 0 := by
  classical
  let E (s : ℂ) := toConv (semisimpleTangentExponential D hD s)
  let P := toConv p
  let q (s : ℝ) := (E ((s : ℂ) * z) * P * E (-((s : ℂ) * z))).ofConv
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j ↦
    if w i = w j then pointMatrix b p i j else 0
  have hformula (s : ℝ) (i j : Fin n) :
      pointMatrix b (q s) i j = pointMatrix b p i j *
        Complex.exp ((s : ℂ) * (z * w i - z * w j)) := by
    simp only [q, pointMatrix_mul, E, WithConv.ofConv_toConv,
      pointMatrix_exponential_diagonal D hD b w hw, diagonal_mul, mul_diagonal]
    rw [show (s : ℂ) * (z * w i - z * w j) =
      ((s : ℂ) * z) * w i + (-((s : ℂ) * z)) * w j from by ring, Complex.exp_add]
    ring
  have hlim : Tendsto (fun s ↦ pointMatrix b (q s)) atTop (𝓝 M) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [hformula, M]
    by_cases hw' : w i = w j
    · simp only [hw', if_true, sub_self, mul_zero, Complex.exp_zero, mul_one]
      exact tendsto_const_nhds
    rw [if_neg hw']
    rcases lt_or_gt_of_ne (fun h ↦ hw' (hz i j h)) with hlt | hgt
    · simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_complex_exp_mul_of_negative_realPart
          (z * w i - z * w j) (by simpa only [Complex.sub_re, sub_neg] using hlt))
    · simp only [htri i j hgt, zero_mul]
      exact tendsto_const_nhds
  have hdet (s : ℝ) : (pointMatrix b (q s)).det = (pointMatrix b p).det := by
    have he : pointMatrix b (E (-((s : ℂ) * z))).ofConv *
        pointMatrix b (E ((s : ℂ) * z)).ofConv = 1 := by
      simp only [E, WithConv.ofConv_toConv, pointMatrix_exponential_diagonal D hD b w hw,
        diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst j
        simp [← Complex.exp_add, add_comm]
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    simp only [q, pointMatrix_mul, det_mul]
    calc
      _ = (pointMatrix b p).det *
          (pointMatrix b (E (-((s : ℂ) * z))).ofConv *
            pointMatrix b (E ((s : ℂ) * z)).ofConv).det := by rw [det_mul]; ring
      _ = _ := by rw [he, det_one, mul_one]
  have hcont : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) := by fun_prop
  have hM : M.det = (pointMatrix b p).det :=
    tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim)
      (by simpa only [Function.comp_def, hdet] using tendsto_const_nhds)
  have hpdet : IsUnit (pointMatrix b p).det := by
    rw [← show p (coefficientMatrix (C := B) b).det = (pointMatrix b p).det from
      p.map_det _]
    exact (isUnit_det_coefficientMatrix (C := B) b).map p
  obtain ⟨q', hq'⟩ := exists_point_of_tendsto_matrix_of_coordinate_surjective
    b hb atTop q M (hM.symm ▸ hpdet) hlim
  exact ⟨q', fun i j ↦ congrFun (congrFun hq' i) j⟩

/-- The specialization of a block triangular point is the unique point
with the same diagonal blocks that commutes with the differentiated operator. -/
theorem existsUnique_point_semisimpleSpecialization
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (hD : (⨆ a : ℂ, Module.End.eigenspace D.val.toLinearMap a) = ⊤)
    (b : Module.Basis (Fin n) ℂ V) (w : Fin n → ℂ)
    (hw : ∀ j, lieAction V D (b j) = w j • b j)
    (hb : Function.Surjective (coordinateBialgHom (H := B) b))
    (z : ℂ) (hz : ∀ i j, (z * w i).re = (z * w j).re → w i = w j)
    (p : B →ₐ[ℂ] ℂ)
    (htri : (pointMatrix b p).BlockTriangular (fun i ↦ (z * w i).re)) :
    ∃! q : B →ₐ[ℂ] ℂ, Commute (atPoint q inferInstance) (lieAction V D) ∧
      ∀ i j, w i = w j → pointMatrix b q i j = pointMatrix b p i j := by
  obtain ⟨q, hq⟩ := exists_point_blockDiagonalPart_of_semisimple D hD b w hw hb z hz p
    (fun _ _ h ↦ htri h)
  refine ⟨q, ⟨(point_commutes_with_tangent_iff_blockDiagonal D b w hw q).mpr
    (fun i j h ↦ by rw [hq, if_neg h]), fun i j h ↦ by rw [hq, if_pos h]⟩, ?_⟩
  rintro r ⟨hr, hr'⟩
  apply pointMatrix_injective_of_coordinate_surjective b hb
  ext i j
  rw [hq]
  by_cases h : w i = w j
  · rw [if_pos h, hr' i j h]
  · rw [if_neg h, (point_commutes_with_tangent_iff_blockDiagonal D b w hw r).mp hr i j h]

end ClassicalFPP.RationalComodule
