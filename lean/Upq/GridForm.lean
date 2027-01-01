import Upq.GridSymmetry

/-! # The normalized Bargmann form on the polynomial ring -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace Upq.Compact MvPolynomial Finset

namespace Grid
variable {p q : ℕ}

def bar : Poly p q r s →ₗ⋆[ℂ] Poly p q r s where
  toFun := MvPolynomial.map (starRingEnd ℂ)
  map_add' := map_add _
  map_smul' := by
    intro c f
    rw [← C_mul',map_mul,map_C,C_mul']

def line (a b : ℤ) (r s : ℕ) (g : RealGroup p q) :=
  let z := (lift_exists g).choose
  (z * upperDet g) ^ (-(a+b)) * z^r * (conj z)^s

/-- The two polynomial arguments of the Bargmann kernel. -/
def form (a b : ℤ) (g : RealGroup p q) : Sesqui (Poly p q r s) :=
  let B := basisMonomials (Slot p q r s) ℂ
  (B.constr ℂ fun m ↦ B.constr ℂ fun n ↦ line a b r s g * ∏ j, factor g m n j).comp bar

theorem form_mon (a b : ℤ) (g : RealGroup p q) (m n : Expo p q r s) :
    form a b g (mon m) (mon n) = line a b r s g * ∏ j, factor g m n j := by
  have h : bar (mon m) = mon m := by
    change MvPolynomial.map (starRingEnd ℂ) (monomial m 1) = monomial m 1
    rw [map_monomial,map_one]
  let B := basisMonomials (Slot p q r s) ℂ
  change (B.constr ℂ fun m ↦ B.constr ℂ fun n ↦ line a b r s g * ∏ j, factor g m n j) (bar (mon m)) (mon n) = _
  rw [h,show mon m = B m from rfl,show mon n = B n from rfl,
    Module.Basis.constr_basis,Module.Basis.constr_basis]

theorem expand_form {a b : ℤ} {g : RealGroup p q} (ω : Sesqui V) (e : Poly p q r s ≃ₗ[ℂ] V)
    (he : ∀ m n, ω (e (mon m)) (e (mon n)) = product a b g m n)
    (f k) : ω (e f) (e k) =
    ∑ m ∈ f.support, ∑ n ∈ k.support, conj (coeff m f) * coeff n k * product a b g m n := by
  conv_lhs => rw [expand f,expand k]
  simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,he]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  ring

theorem eval_form (hd : (r:ℤ)-s = a-b) (g : RealGroup p q) (f k : Poly p q r s) :
    form a b g f k =
    ∑ m ∈ f.support, ∑ n ∈ k.support, conj (coeff m f) * coeff n k * product a b g m n :=
  expand_form (form a b g) (LinearEquiv.refl ℂ _) (by
    intro m n
    change form a b g (mon m) (mon n) = _
    rw [form_mon,line,(lift_exists g).choose_spec.cancel hd,product]) f k

theorem continuous_form (hd : (r:ℤ)-s = a-b) (f k : Poly p q r s) :
    Continuous fun g ↦ form a b g f k := by
  simp_rw [eval_form hd]
  exact continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun n _ ↦
    continuous_const.mul (continuous_product m n hd)

theorem symmetry_form (hd : (r:ℤ)-s = a-b) (g : RealGroup p q) (f k : Poly p q r s) :
    conj (form a b g f k) = form a b g⁻¹ k f := by
  rw [eval_form hd,eval_form hd,sum_comm (s := k.support)]
  simp only [map_sum,map_mul,Complex.conj_conj,conjugate_product _ _ hd]
  exact sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ by rw [mul_comm (coeff m f)]

end Grid
end Upq.Oscillator
end
