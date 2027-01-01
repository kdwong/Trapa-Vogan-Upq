import Upq.OscillatorColumns

/-! # The change of Cartan coefficients under extension by constants -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule
namespace Stage
variable (F : Stage S r s)
variable {F} {F' : Stage S (r+1) (s+1)}
variable {A : F.Actions} {A' : F'.Actions} {c : Columns r s}
namespace ColumnsExtension.Lift

variable {e : ColumnsExtension A A' c} (L : e.Lift)

theorem matrix (t : Cartan (min D.p D.q)) (x y : F.J.B.V) :
    F'.E.matrix (P.a t) (L.map x) (L.map y) =
      ((amplitude t ^ 2 : ℝ) : ℂ) * F.E.matrix (P.a t) x y := by
  induction x using F.E.induction with
  | hp u x =>
    induction y using F.E.induction with
    | hp v y =>
      rw [L.pure,L.pure,F'.E.product,F.E.product,e.omega,mul_assoc]
    | hz => simp
    | ha _ _ hx hy => simp only [map_add,hx,hy,mul_add]
    | hs _ _ hx => simp only [map_smul,hx,smul_eq_mul]; ring
  | hz => simp
  | ha _ _ hx hy => simp only [map_add,LinearMap.add_apply,hx,hy,mul_add]
  | hs _ _ hx =>
    simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,hx,smul_eq_mul]
    ring

theorem coefficient (a b : ℤ) (t : Cartan (min D.p D.q)) (x y : F.W.V) :
    (F'.fock a b).C (L.inclusion.map x) (L.inclusion.map y) t =
      weight t * (F.fock a b).C x y t := by
  change (F'.E.matrix (P.a t) (L.map (F.ι x)) (L.map (F.ι y))).re = _
  rw [L.matrix,Complex.re_ofReal_mul,amplitude_sq]
  rfl

private theorem geometric (x : ℝ) :
    HasSum (fun k : ℕ ↦ (Real.cosh x)⁻¹ ^ 2 * (Real.tanh x ^ 2) ^ k) 1 := by
  have hx : 1 - Real.tanh x ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have h := (Real.cosh_pos x).ne'
    field_simp
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have hp : 0 < 1 - Real.tanh x ^ 2 := by rw [hx]; positivity
  have h := (hasSum_geometric_of_lt_one (sq_nonneg _) (sub_pos.mp hp)).mul_left
    ((Real.cosh x)⁻¹ ^ 2)
  rwa [← hx,mul_inv_cancel₀ hp.ne',hx] at h

theorem added (a b : ℤ) :
    (F.fock a b).AddedColumns (F'.fock a b) L.inclusion := by
  intro t
  refine ⟨fun i k ↦ (Real.cosh (t i))⁻¹ ^ 2 * (Real.tanh (t i) ^ 2) ^ k,
    fun i ↦ geometric _,fun i k ↦ by simp only [pow_succ _ k,mul_assoc],?_⟩
  intro x y
  simp only [pow_zero,mul_one]
  exact L.coefficient a b t x y

end ColumnsExtension.Lift
end Stage
end Upq.Oscillator
end
