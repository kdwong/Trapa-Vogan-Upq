import Upq.GridVacuum

/-! # The four blocks of the vacuum coefficient of the Lie algebra action -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable (a b : ℤ) (g : RealGroup p q) (i : Fin p) (k : Fin q)

def vac (r s : ℕ) (c d : Index p q) :=
  form (r := r) (s := s) a b g (rowAction (a+s) c d 1) 1

theorem vac_upper (hd : (r:ℤ)-s = a-b) (l : Fin p) :
    vac a b g r s (.inl i) (.inl l) =
      if i = l then (a:ℂ) * correction g a b r else 0 := by
  rw [vac,row_on_one a b (by rfl) hd,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,vacuum_value _ _ _ hd]
  simp [Upq.vacuum,apply_ite (starRingEnd ℂ),ite_mul]

theorem vac_lower (hd : (r:ℤ)-s = a-b) (l : Fin q) :
    vac a b g r s (.inr k) (.inr l) =
      if k = l then (b:ℂ) * correction g a b r else 0 := by
  rw [vac,row_on_one a b (by rfl) hd,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,vacuum_value _ _ _ hd]
  simp [Upq.vacuum,apply_ite (starRingEnd ℂ),ite_mul]

theorem vac_forward (hd : (r:ℤ)-s = a-b) :
    vac a b g r s (.inl i) (.inr k) =
      (r:ℂ) * (conj (graph g (.inr k) (.inl i)) * correction g a b r) := by
  rw [vac,row_on_one_cross (by norm_num [sign]),Fintype.sum_sum_type]
  norm_num [sign,map_sum,LinearMap.sum_apply,quadratic,twist,vacuum_value _ _ _ hd]

theorem vac_backward (hd : (r:ℤ)-s = a-b) :
    vac a b g r s (.inr k) (.inl i) =
      (s:ℂ) * (graph g (.inr k) (.inl i) * correction g a b r) := by
  rw [vac,row_on_one_cross (by norm_num [sign]),Fintype.sum_sum_type]
  have hm (j : Index r s) : X (.inr k,j) * X (.inl i,j) =
      (X (.inl i,j) * X (.inr k,j) : Poly p q r s) := mul_comm _ _
  norm_num [sign,hm,map_sum,LinearMap.sum_apply,quadratic,twist,
    vacuum_value _ _ _ hd]

end Upq.Oscillator.Grid
end
