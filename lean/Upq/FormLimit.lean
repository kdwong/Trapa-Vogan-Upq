import Upq.QuadraticLimit
import Upq.Gram

/-! # Eventual signs for convergent forms -/

noncomputable section
open Filter Topology Finset
namespace Upq.Sesqui
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Positive (H : Sesqui V) : Prop := ∀ x, x ≠ 0 → 0 < (H x x).re

def NegativeSquare (H : Sesqui V) : Prop := ∃ x, (H x x).re < 0

def Converges (H : ℕ → Sesqui V) (B : Sesqui V) : Prop :=
  ∀ x y, Tendsto (fun n ↦ (H n x y).re) atTop (𝓝 (B x y).re)

theorem real_expansion {ι : Type} [Fintype ι] (H : Sesqui V) (b : ι → V) (x : ι → ℝ) :
    (H (∑ i, (x i : ℂ) • b i) (∑ j, (x j : ℂ) • b j)).re =
      Quadratic.value (fun i j ↦ (H (b i) (b j)).re) x := by
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
    Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul,
    mul_sum, Quadratic.value, mul_assoc]
  rw [sum_comm]
  simp only [mul_left_comm]

variable {H : ℕ → Sesqui V} {B : Sesqui V}

theorem Converges.negative (h : Converges H B) (hB : NegativeSquare B) :
    ∀ᶠ n in atTop, NegativeSquare (H n) := by
  obtain ⟨x,hx⟩ := hB
  filter_upwards [(h x x).eventually (gt_mem_nhds hx)] with n hn
  exact ⟨x,hn⟩

theorem Converges.positive [FiniteDimensional ℂ V] (h : Converges H B) (hB : Positive B) :
    ∀ᶠ n in atTop, Positive (H n) := by
  let := Module.restrictScalars ℝ ℂ V
  let := IsScalarTower.restrictScalars ℝ ℂ V
  let := FiniteDimensional.trans ℝ ℂ V
  let I := Fin (Module.finrank ℝ V)
  let b := Module.finBasis ℝ V
  let G := fun (T : Sesqui V) (i j : I) ↦ (T (b i) (b j)).re
  have he (T : Sesqui V) (x : I → ℝ) : Quadratic.value (G T) x =
      (T (b.equivFun.symm x) (b.equivFun.symm x)).re := by
    rw [Module.Basis.equivFun_symm_apply]
    simpa only [Complex.coe_smul] using (real_expansion T b x).symm
  have hp : ∀ x, x ≠ 0 → 0 < Quadratic.value (G B) x := by
    intro x hx
    rw [he]
    exact hB _ (fun hz ↦ hx (b.equivFun.symm.injective (hz.trans (map_zero _).symm)))
  have hg : Tendsto (fun n ↦ G (H n)) atTop (𝓝 (G B)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h (b i) (b j)
  filter_upwards [hg.eventually (Quadratic.positive_near hp)] with n hn
  intro v hv
  have hx := hn (b.equivFun v) (fun hz ↦ hv (b.equivFun.injective (hz.trans (map_zero _).symm)))
  rwa [he, LinearEquiv.symm_apply_apply] at hx

end Upq.Sesqui
