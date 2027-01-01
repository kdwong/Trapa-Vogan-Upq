import Upq.GridDifferentiable

/-! # Infinitesimal covariance and the derivative of a sesquilinear form -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable {γ : ℝ → RealGroup p q} {M : LieMatrix p q} {t : ℝ}

def SmoothAt (B : ℝ → Sesqui (Poly p q r s)) (t : ℝ) : Prop :=
  ∀ u v, DifferentiableAt ℝ (fun z ↦ B z u v) t

variable {B : ℝ → Sesqui (Poly p q r s)}

def SmoothAt.rate (h : SmoothAt B t) : Sesqui (Poly p q r s) where
  toFun u :=
    { toFun v := deriv (fun z ↦ B z u v) t
      map_add' := by
        intro x y
        simp only [map_add]
        exact ((h u x).hasDerivAt.add (h u y).hasDerivAt).deriv
      map_smul' := by
        intro c x
        simp only [map_smul,smul_eq_mul,RingHom.id_apply]
        exact ((h u x).hasDerivAt.const_mul c).deriv }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro x
    change deriv (fun z ↦ B z (u+v) x) t = _ + _
    simp only [map_add,LinearMap.add_apply]
    exact ((h u x).hasDerivAt.add (h v x).hasDerivAt).deriv
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro x
    change deriv (fun z ↦ B z (c • u) x) t = conj c • _
    simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
    exact ((h u x).hasDerivAt.const_mul (conj c)).deriv

theorem SmoothAt.has (h : SmoothAt B t) (u v) :
    HasDerivAt (fun z ↦ B z u v) (h.rate u v) t := (h u v).hasDerivAt

structure Commutators (M : LieMatrix p q) (R : Module.End ℂ (Poly p q r s)) : Prop where
  first : ∀ i j u, R (creator i j u) = creator i j (R u) + ∑ k, M k i • creator k j u
  second : ∀ i j u, R (annihilator i j u) =
    annihilator i j (R u) + ∑ k, conj (M k i) • annihilator k j u

variable {R : Module.End ℂ (Poly p q r s)}

theorem SmoothAt.equations (h : SmoothAt B t) (hk : Tangent γ M t)
    (hc : ∀ z, Covariant (γ z) (B z)) (hr : Commutators M R) :
    Covariant (γ t) (h.rate - (B t).comp R) := by
  constructor <;> intro j u v i
  · have hh := HasDerivAt.fun_sum (u := univ) (fun k _ ↦
      (hk k i).star.fun_mul (h.has u (annihilator k j v)))
    simp only [← starRingEnd_apply,← (hc _).first] at hh
    have he := (h.has (creator i j u) v).unique hh
    rw [sum_add_distrib] at he
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,he,hr.first,map_add,LinearMap.add_apply,
      map_sum,LinearMap.sum_apply,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,(hc t).first,
      mul_sub,sum_sub_distrib]
    suffices h' : ∑ k, conj ((parts (γ t) * M) k i) * B t u (annihilator k j v) =
        ∑ l, conj (M l i) * ∑ k, conj (parts (γ t) k l) * B t u (annihilator k j v) by
      rw [h']; abel
    simp only [Matrix.mul_apply,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  · have hh := HasDerivAt.fun_sum (u := univ) (fun k _ ↦
      (hk k i).fun_mul (h.has u (creator k j v)))
    simp only [← (hc _).second] at hh
    have he := (h.has (annihilator i j u) v).unique hh
    rw [sum_add_distrib] at he
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,he,hr.second,map_add,LinearMap.add_apply,
      map_sum,LinearMap.sum_apply,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,(hc t).second,
      starRingEnd_self_apply,mul_sub,sum_sub_distrib]
    suffices h' : ∑ k, (parts (γ t) * M) k i * B t u (creator k j v) =
        ∑ l, M l i * ∑ k, parts (γ t) k l * B t u (creator k j v) by
      rw [h']; abel
    simp only [Matrix.mul_apply,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem SmoothAt.derived (h : SmoothAt B t) (hk : Tangent γ M t)
    (hc : ∀ z, Covariant (γ z) (B z)) (hr : Commutators M R)
    (h0 : HasDerivAt (fun z ↦ B z 1 1) (B t (R 1) 1) t) (u v) :
    HasDerivAt (fun z ↦ B z u v) (B t (R u) v) t := by
  have he := (h.equations hk hc hr).zero (sub_eq_zero.mpr ((h.has 1 1).unique h0))
  have hd := h.has u v
  rw [sub_eq_zero.mp he] at hd
  exact hd

end Upq.Oscillator.Grid
end
