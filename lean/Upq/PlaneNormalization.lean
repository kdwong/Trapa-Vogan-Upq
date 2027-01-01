import Upq.PlaneCoefficients
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # The common normalization of the rank-one beta integrals -/

noncomputable section
namespace Upq.Angular
open Finset Filter Topology

/-- The radial terms in Garrett, §2, after angular integration.
The factor π, common to every compact type, is left in the
normalizing scalar. -/
def radialIntegral (d l : ℕ) (x : ℝ) : ℝ :=
  (∑ a ∈ range (l+1), (-1 : ℝ)^a * l.choose a * (d+l).choose a *
    a.factorial * Real.Gamma (x+d/2+((l-a : ℕ) : ℝ))) /
      Real.Gamma (x+d/2+1+l)

private theorem gamma_shift {z : ℝ} (hz : 0 < z) (l : ℕ) :
    Real.Gamma (z+l) = Real.Gamma z * rising z l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.cast_succ,← add_assoc,Real.Gamma_add_one (by positivity : z+l ≠ 0),ih]
    unfold rising
    rw [prod_range_succ]
    ring

theorem radialIntegral_clear (d l : ℕ) {x : ℝ} (hx : 0 < x) :
    radialIntegral d l x * rising (x+d/2+1) l =
      radialIntegral d 0 x * betaSum d l x := by
  have hz : 0 < x+d/2 := by positivity
  have hz' : 0 < x+d/2+1 := by positivity
  have he (k : ℕ) : radialIntegral d k x =
      Real.Gamma (x+d/2) * betaSum d k x /
      (Real.Gamma (x+d/2+1) * rising (x+d/2+1) k) := by
    rw [radialIntegral,gamma_shift hz',betaSum,mul_sum]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [gamma_shift hz]
    ring
  rw [he,he 0,betaSum_eq d 0,rising_zero,rising_zero]
  have h₁ := (Real.Gamma_pos_of_pos hz').ne'
  have h₂ := (rising_pos hz' l).ne'
  generalize rising (x+d/2+1) l = b at h₂ ⊢
  field_simp

/-- A nonzero coefficient of the intertwining family at the specified
parameter. A common scalar is allowed to depend on the regular parameter,
including when a pole has to be removed. -/
structure PlaneLimit (d : ℕ) (t : ℝ) (u : ℕ → ℂ) : Prop where
  nonzero : ∃ l, u l ≠ 0
  regular : ∃ (z : ℕ → ℝ) (c : ℕ → ℂ), (∀ k, 0 < z k) ∧ Tendsto z atTop (𝓝 t) ∧
    ∀ l, Tendsto (fun k ↦ c k * (radialIntegral d l (z k) : ℂ)) atTop (𝓝 (u l))

theorem PlaneLimit.coefficients {d t u} (h : PlaneLimit d t u) :
    PlaneCoefficients d t u := by
  refine ⟨h.nonzero,?_⟩
  intro l
  obtain ⟨z,c,hp,hz,hc⟩ := h.regular
  have h₁ : Continuous (fun x : ℝ ↦ (rising (x+d/2+1) l : ℂ)) := by
    unfold rising
    fun_prop
  have h₂ : Continuous (fun x : ℝ ↦ (betaSum d l x : ℂ)) := by
    simp only [betaSum_product]
    fun_prop
  apply tendsto_nhds_unique ((hc l).mul ((h₁.tendsto t).comp hz))
  apply ((hc 0).mul ((h₂.tendsto t).comp hz)).congr'
  filter_upwards with k
  simp only [Function.comp_apply,mul_assoc,← Complex.ofReal_mul,radialIntegral_clear d l (hp k)]

theorem radial_normalized (d l : ℕ) {x : ℝ} (hx : 0 < x) :
    (x+d/2) * radialIntegral d l x = scalar d l x := by
  have hz : 0 < x+d/2 := by positivity
  have h0 : (x+d/2) * radialIntegral d 0 x = 1 := by
    simp [radialIntegral,Real.Gamma_add_one hz.ne']
    have := (Real.Gamma_pos_of_pos hz).ne'
    field_simp
  apply beta_normalize _ _ hx.le
  rw [mul_assoc,radialIntegral_clear d l hx,← mul_assoc,h0,one_mul]

/-- A single scale and a single approach to the wall work for all
strings, including the case of equal angular and radial parameters. -/
theorem PlaneLimit.normalized (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    PlaneLimit d t (fun l ↦ (scalar d l t : ℂ)) := by
  let z (k : ℕ) : ℝ := t + 1/(k+1)
  have hz (k : ℕ) : 0 < z k := by unfold z; positivity
  have he : Tendsto z atTop (𝓝 t) := by
    simpa [z] using (tendsto_const_nhds (x := t)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨⟨0,by simp⟩,z,fun k ↦ ((z k+d/2 : ℝ) : ℂ),hz,he,?_⟩
  intro l
  have hc : ContinuousAt (fun x : ℝ ↦ (scalar d l x : ℂ)) t := by
    unfold scalar
    fun_prop (disch := positivity)
  apply (hc.tendsto.comp he).congr'
  filter_upwards with k
  simp only [Function.comp_apply,← Complex.ofReal_mul,radial_normalized d l (hz k)]

end Upq.Angular
end
