import Upq.SeeSaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The ordinary oscillator representation and the common Cartan measure -/

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace Upq

/-- A strictly positive density of finite mass which is identically one
in a neighbourhood of the origin. No decay estimate uniform in the two
ranks is needed. -/
theorem Cartan.finite_density {d : ℕ} (μ : Measure (Cartan d))
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    ∃ w : Cartan d → ℝ≥0, Measurable w ∧ (∀ t, 0 < w t) ∧
      (∀ᶠ t in 𝓝 0, w t = 1) ∧ IsFiniteMeasure (μ.withDensity fun t ↦ w t) ∧
        (μ.withDensity fun t ↦ w t).IsOpenPosMeasure := by
  classical
  obtain ⟨g,hp,hm,hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ ENNReal.top_ne_zero
  let B := Metric.ball (0 : Cartan d) 1
  have hB : MeasurableSet B := measurableSet_ball
  let w := B.piecewise (fun _ ↦ (1 : ℝ≥0)) g
  have hw : Measurable w := measurable_const.piecewise hB hm
  have hpos (t) : 0 < w t := by
    by_cases ht : t ∈ B
    · simp [w,ht]
    · simpa [w,ht] using hp t
  refine ⟨w,hw,hpos,?_,?_,?_⟩
  · have hb : ∀ᶠ t in 𝓝 0, t ∈ B := Metric.ball_mem_nhds _ zero_lt_one
    exact hb.mono fun t ht ↦ by simp [w,ht]
  · apply isFiniteMeasure_withDensity
    apply ne_of_lt
    have hle : (∫⁻ t, (w t : ℝ≥0∞) ∂μ) ≤
        ∫⁻ t, (g t : ℝ≥0∞) + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂μ := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ B <;> simp [w,ht]
    apply lt_of_le_of_lt hle
    rw [lintegral_add_left hm.coe_nnreal_ennreal, lintegral_indicator hB,
      setLIntegral_const,one_mul]
    exact ENNReal.add_lt_top.mpr ⟨hi,measure_ball_lt_top⟩
  · have ha : μ ≪ μ.withDensity (fun t ↦ w t) :=
      withDensity_absolutelyContinuous' hw.coe_nnreal_ennreal.aemeasurable
        (Eventually.of_forall fun t ↦ ENNReal.coe_ne_zero.mpr (hpos t).ne')
    exact ⟨fun U hU hn h0 ↦ (hU.measure_pos μ hn).ne' (ha h0)⟩

namespace Fock
variable {D : Datum} {a b : ℤ} {r s : ℕ}

/-- The squared modulus of the constant coefficient of a unit vector
whose successive squared coefficients have ratio tanh²(t). -/
theorem vacuum_sq {u : ℕ → ℝ} {t : ℝ} (h : HasSum u 1)
    (hr : ∀ k, u (k+1) = u k * Real.tanh t ^ 2) :
    u 0 = (Real.cosh t)⁻¹ ^ 2 := by
  have hs := (hasSum_nat_add_iff' 1).mpr h
  simp only [hr,Finset.range_one,Finset.sum_singleton] at hs
  have he := hs.unique (h.mul_right (Real.tanh t ^ 2))
  rw [one_mul,Real.tanh_eq_sinh_div_cosh] at he
  rw [show u 0 = 1 - (Real.sinh t / Real.cosh t) ^ 2 by linarith]
  have hn := (Real.cosh_pos t).ne'
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq t]

/-- The same vectors, forms, and coinvariant maps, with the scalar
coefficient expressed relative to the measure of density w. -/
def rescale (F : Fock D a b r s) (w : Cartan (min D.p D.q) → ℝ≥0) :
    Fock D a b r s := { F with C := fun x y t ↦ F.C x y t / w t }

variable {F : Fock D a b r s} {w : Cartan (min D.p D.q) → ℝ≥0}
    {μ : Measure (Cartan (min D.p D.q))}

theorem Pairing.rescale (h : F.Pairing μ) (hm : Measurable w) (hp : ∀ t, 0 < w t)
    (he : ∀ᶠ t in 𝓝 0, w t = 1) :
    (F.rescale w).Pairing (μ.withDensity (fun t ↦ w t)) := by
  have hc (x y) : (fun t ↦ w t • (F.rescale w).C x y t) = F.C x y := by
    funext t
    rw [NNReal.smul_def,smul_eq_mul]
    exact mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr (hp t).ne')
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    apply (h.continuous x y).congr_of_eventuallyEq
    exact he.mono fun t ht ↦ by simp [Fock.rescale,ht]
  · intro x y
    simp only [Fock.rescale,he.self_of_nhds,NNReal.coe_one,div_one]
    exact h.identity x y
  · intro x y
    rw [integrable_withDensity_iff_integrable_smul hm,hc]
    exact h.integrable x y
  · obtain ⟨H,hH⟩ := h.integral
    refine ⟨H,fun x y ↦ ?_⟩
    rw [integral_withDensity_eq_integral_smul hm,hc]
    exact hH x y

/-- Orthogonal sums of the two conjugate column actions. On each
hyperbolic plane u is the squared coefficient sequence of its vacuum. -/
def AddedColumns (F : Fock D a b r s) (F' : Fock D a b (r+1) (s+1))
    {c : Columns r s} (j : F.P.Inclusion F'.P c) : Prop :=
  ∀ t : Cartan (min D.p D.q), ∃ u : Fin (min D.p D.q) → ℕ → ℝ,
    (∀ i, HasSum (u i) 1) ∧
    (∀ i k, u i (k+1) = u i k * Real.tanh (t i) ^ 2) ∧
    ∀ x y, F'.C (j.map x) (j.map y) t = (∏ i, u i 0) * F.C x y t

theorem AddedColumns.tensor {F' : Fock D a b (r+1) (s+1)} {c : Columns r s}
    {j : F.P.Inclusion F'.P c} (h : F.AddedColumns F' j) (w) :
    (F.rescale w).TensorRule (F' := F'.rescale w) j := by
  intro x y t
  obtain ⟨u,hu,hr,hj⟩ := h t
  change F'.C (j.map x) (j.map y) t / (w t : ℝ) = _
  have he : (∏ i, u i 0) = (∏ i, (Real.cosh (t i))⁻¹) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ vacuum_sq (hu i) (hr i)
  rw [hj x y,he,pow_two,mul_div_assoc]
  rfl

open ClassicalFPP CategoryTheory ClassicalFPP.Representations
open PolynomialSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Orthogonal irreducible summands of the compact Cauchy decomposition.
The direct sum is expressed by uniqueness of the expansion of a vector. -/
def SchurDecomposition (F : Fock D a b r s) : Prop := ∀ Q : Shape D.p D.q,
  ∃ j : ∀ i : D.Summand a b Q,
      Compact.highest D.unitAction i.1.val →ₗ⋆[ℂ] Harmonic F.P Q,
    (∀ z, ∃! x : D.Source a b Q, ∑ i, j i (x i) = z) ∧
    (∀ i x y, F.metric (j i y).val (j i x).val = D.H.toForm x.val y.val) ∧
    ∀ i k, i ≠ k → ∀ y x, F.metric (j i y).val (j k x).val = 0

theorem SchurDecomposition.cauchy (h : F.SchurDecomposition) : F.Cauchy := by
  intro Q
  obtain ⟨j,hu,hd,ho⟩ := h Q
  let L : D.Source a b Q →ₗ⋆[ℂ] Harmonic F.P Q :=
    ∑ i, (j i).comp (LinearMap.proj i)
  have he (x) : L x = ∑ i, j i (x i) := by
    simp only [L,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  have hb : Function.Bijective L := by
    constructor
    · intro x y e
      exact (hu (L y)).unique ((he x).symm.trans e) (he y).symm
    · intro z
      obtain ⟨x,hx,_⟩ := hu z
      exact ⟨x,(he x).trans hx⟩
  refine ⟨LinearEquiv.ofBijective L hb,?_⟩
  intro x y
  change F.metric (L y).val (L x).val = _
  rw [he,he,D.limitForm_apply]
  simp only [Submodule.coe_sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i,hd]
  · intro k _ hki
    exact ho _ _ hki _ _
  · simp

/-- The invariant integral on the algebraic tensor product before
passage to coinvariants. The relations are the infinitesimal action
of the smaller Lie algebra on that tensor product. -/
def TensorPairing (F : Fock D a b r s) (μ : Measure (Cartan (min D.p D.q))) : Prop :=
  (∀ x y, ContinuousAt (F.C x y) 0) ∧
  (∀ x y, F.C x y 0 = (F.metric x y).re) ∧
  (∀ x y, Integrable (F.C x y) μ) ∧
  ∃ (B : Representations.{0} F.G.pair) (q : B ⟶ F.T) (ι : F.P.V →ₗ[ℂ] B.V)
      (ρ : D.G.g →ₗ⁅ℂ⁆ Module.End ℂ B.V) (H : F.G.Form B),
    Function.Surjective (linearMap q) ∧
    (∀ x, linearMap q (ι x) = F.π x) ∧
    LinearMap.ker (linearMap q) = Submodule.span ℂ {z | ∃ Z v, ρ Z v = z} ∧
    (∀ Z v w, H.toForm (ρ Z v) w = 0) ∧
    ∀ x y, (H.toForm (ι x) (ι y)).re = ∫ t, F.C x y t ∂μ

theorem TensorPairing.pairing (h : F.TensorPairing μ) : F.Pairing μ := by
  obtain ⟨hc,hi,ht,B,q,ι,ρ,H,hq,hι,hk,hρ,hH⟩ := h
  have hv (v) (hz : linearMap q v = 0) (w) : H.toForm v w = 0 := by
    have hm : v ∈ LinearMap.ker (linearMap q) := hz
    clear hz
    rw [hk] at hm
    induction hm using Submodule.span_induction with
    | mem v hv => obtain ⟨Z,u,rfl⟩ := hv; exact hρ Z u w
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha,hb]
    | smul _ _ _ ha => simp [ha]
  obtain ⟨b,hb,_⟩ := H.exists_descendedForm q hq hv
  refine ⟨hc,hi,ht,b,fun x y ↦ ?_⟩
  rw [← hι,← hι,hb]
  exact hH x y

end Fock

/-- Ordinary Fock realizations in the stable range with the unweighted
Cartan measure. Convergence is required only above a fixed dimension
bound for the source. See entry 4 of the catalogue of assumptions for the individual
results on harmonics, reciprocity, theta quotients and the pairing. -/
axiom External.ordinaryFock (D : Datum) (a b : ℤ) (_ : 0 < D.p) (_ : 0 < D.q) :
    ∃ μ : Measure (Cartan (min D.p D.q)), IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
    ∃ N : ℕ, ∃ M : ∀ r s : ℕ, D.p+D.q ≤ r → D.p+D.q ≤ s →
        (r : ℤ) - s = a - b → Fock D a b r s,
      ∀ r s hr hs hd, let F := M r s hr hs hd
      F.SchurDecomposition ∧ F.SeeSaw ∧ F.Duality ∧ (N ≤ r+s → F.TensorPairing μ) ∧
        ∃ j : F.P.Inclusion (M (r+1) (s+1) (by omega) (by omega) (by omega)).P
           (Columns.standard hr hs),
          F.AddedColumns (M (r+1) (s+1) (by omega) (by omega) (by omega)) j

/-- The tower and its common finite measure follow from the ordinary
realizations, without any hypothesis on limits of invariant forms. -/
theorem External.oscillator (D : Datum) (a b : ℤ) (hp : 0 < D.p) (hq : 0 < D.q) :
    ∃ (r s : ℕ) (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s),
      (r : ℤ) - s = a - b ∧
      ∃ ν : Measure (Cartan (min D.p D.q)), IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧
      ∃ F : ∀ n : ℕ, Fock D a b (r+n) (s+n),
        (∀ n, (F n).Cauchy) ∧ (∀ n, (F n).SeeSaw) ∧ (∀ n, (F n).Duality) ∧
        (∀ n, (F n).Pairing ν) ∧
        ∀ n, ∃ j : (F n).P.Inclusion (F (n+1)).P
          (Columns.standard (hr.trans (Nat.le_add_right r n)) (hs.trans (Nat.le_add_right s n))),
          (F n).TensorRule (F' := F (n+1)) j := by
  obtain ⟨μ,hl,ho,N,M,hM⟩ := External.ordinaryFock D a b hp hq
  obtain ⟨w,hm,hw,he,hf,hp'⟩ := Cartan.finite_density μ
  let r := D.p+D.q + N + (a-b).toNat
  let s := D.p+D.q + N + (b-a).toNat
  have hr : D.p+D.q ≤ r := by unfold r; omega
  have hs : D.p+D.q ≤ s := by unfold s; omega
  have hd : (r : ℤ) - s = a - b := by unfold r s; omega
  let F (n : ℕ) := M (r+n) (s+n) (by omega) (by omega) (by omega)
  have h (n : ℕ) := hM (r+n) (s+n) (by omega) (by omega) (by omega)
  refine ⟨r,s,hr,hs,hd,_,hf,hp',fun n ↦ (F n).rescale w,
    fun n ↦ (h n).1.cauchy,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨hc,hs',hi,hr'⟩ := (h n).2.1
    exact ⟨hc,hs',hi,hr'⟩
  · intro n
    obtain ⟨hm',hc⟩ := (h n).2.2.1
    exact ⟨hm',hc⟩
  · exact fun n ↦ ((h n).2.2.2.1 (by unfold r; omega)).pairing.rescale hm hw he
  · intro n
    obtain ⟨j,hj⟩ := (h n).2.2.2.2
    exact ⟨j,hj.tensor w⟩

theorem ThetaFamily.exists_of_oscillator (D : Datum) (a b : ℤ)
    (hp : 0 < D.p) (hq : 0 < D.q) : Nonempty (ThetaFamily D a b) := by
  obtain ⟨r,s,hr,hs,hd,ν,hf,ho,F,hc,hss,hdc,hp',hj⟩ := External.oscillator D a b hp hq
  choose j h using hj
  exact ⟨@ThetaFamily.mk D a b r s hr hs hd ν hf ho F hc (fun n ↦ (hss n).stable) hdc hp' j h⟩

end Upq