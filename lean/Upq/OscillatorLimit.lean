import Upq.ThetaFamily

/-! # The limit in Lemma 3.4 on the transported multiplicity spaces -/

noncomputable section
open ClassicalFPP MeasureTheory Filter Topology
namespace Upq.ThetaFamily

variable {D : Datum} {a b : ℤ} (U : ThetaFamily D a b) (Q : Shape D.p D.q)

def coefficient (n : ℕ) (x y : D.Source a b Q) :=
  (U.fibre n).C (U.representative Q n y) (U.representative Q n x)

theorem coefficient_zero (x y : D.Source a b Q) :
    U.coefficient Q 0 x y 0 = (D.limitForm a b Q x y).re := by
  rw [coefficient, (U.pairing 0).identity]
  exact congrArg Complex.re (Classical.choose_spec (U.cauchy 0 Q) x y)

theorem coefficient_power (n : ℕ) (x y : D.Source a b Q) (t) :
    U.coefficient Q n x y t = Cartan.weight t ^ n * U.coefficient Q 0 x y t := by
  induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih =>
    have he : U.coefficient Q (n+1) x y t = Cartan.weight t * U.coefficient Q n x y t := by
      unfold coefficient
      rw [representative_succ, representative_succ, U.tensor]
      simp only [Cartan.weight, pow_two, Finset.prod_mul_distrib]
    rw [he, ih, pow_succ']
    ring

def form (n : ℕ) : (U.stage n).G.Form (U.stage n).T :=
  Classical.choose (U.pairing n).integral

def normalizer (n : ℕ) := Peak.massAt U.measure Cartan.weight n

theorem normalizer_pos (n : ℕ) : 0 < U.normalizer n := (Cartan.peak U.measure).mass_pos n

def normalized (n : ℕ) : Sesqui (D.Source a b Q) :=
  ((U.normalizer n)⁻¹ : ℝ) • (U.stage n).pull (U.form n) Q

theorem normalized_apply (n : ℕ) (x y : D.Source a b Q) :
    (U.normalized Q n x y).re =
      (((U.stage n).pull (U.form n) Q) x y).re / U.normalizer n := by
  change ((U.normalizer n)⁻¹ • (((U.stage n).pull (U.form n) Q) x y) : ℂ).re = _
  rw [Complex.smul_re, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem normalized_integral (n : ℕ) (x y : D.Source a b Q) :
    (U.normalized Q n x y).re =
      (∫ t, Cartan.weight t ^ n * U.coefficient Q 0 x y t ∂U.measure) / U.normalizer n := by
  rw [normalized_apply]
  have he : (((U.stage n).pull (U.form n) Q) x y).re =
      ∫ t, U.coefficient Q n x y t ∂U.measure :=
    Classical.choose_spec (U.pairing n).integral (U.representative Q n y) (U.representative Q n x)
  rw [he]
  simp only [U.coefficient_power Q n x y]

theorem convergence : Sesqui.Converges (U.normalized Q) (D.limitForm a b Q) := by
  intro x y
  simp only [normalized_integral, ← U.coefficient_zero Q x y]
  exact Cartan.limit U.measure ((U.pairing 0).continuous _ _) ((U.pairing 0).integrable _ _)

end Upq.ThetaFamily
