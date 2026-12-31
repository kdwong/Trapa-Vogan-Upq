import Upq.Aq.RootPartition

/-! # Extraction of the constant term in the noncompact symmetric algebra -/

noncomputable section
open Finset Equiv Filter
open scoped Classical
namespace Upq.Aq.Pf.Refine
variable {p q : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  (C : α → ℤ) (B : Fin q → ℤ)

theorem power_add (Y : Torus q) (a b : Fin q → ℤ) :
    torusPower Y (a + b) = torusPower Y a * torusPower Y b := by
  simp only [torusPower,Pi.add_apply,zpow_add₀ (Y.nz _),prod_mul_distrib]

theorem power_neg (Y : Torus q) (a : Fin q → ℤ) :
    torusPower Y (-a) = (torusPower Y a)⁻¹ := by
  simp only [torusPower,Pi.neg_apply,zpow_neg,prod_inv_distrib]

omit [Fintype α] in
private theorem power_sum (Y : Torus q) (d : α → Fin q → ℤ) (S : Finset α) :
    ∏ i ∈ S, torusPower Y (d i) = torusPower Y (fun j ↦ ∑ i ∈ S, d i j) := by
  have h : ∏ i ∈ S, torusPower Y (d i) = torusPower Y (∑ i ∈ S, d i) := by
    induction S using Finset.induction_on with
    | empty => simp [torusPower]
    | insert i S hi ih => rw [prod_insert hi,sum_insert hi,ih,power_add]
  rw [h]
  congr 1
  ext j
  rw [Finset.sum_apply]

omit [DecidableEq α] in
private theorem root_term (Y : Torus q) (w : Weight α q) (c : ℂ) (s : α → Fin q → ℕ) :
    c * ((∏ i, (let d := fun j ↦ rootExponent (C i) (B j) (s i j)
      if w.1 i + ∑ j, d j = 0 then (torusPower Y d)⁻¹ else 0)) * torusPower Y w.2) =
    if w.1 = (oppositeWeight C B s).1 then
      c • torusPower Y (w.2 - (oppositeWeight C B s).2) else 0 := by
  simp only [oppositeWeight,prod_ite_zero,mem_univ,forall_const,add_eq_zero_iff_eq_neg,← funext_iff]
  split <;> rename_i h
  · simp only [h,if_true]
    rw [prod_inv_distrib,power_sum,sub_eq_add_neg,power_add,power_neg,smul_eq_mul]
    exact congrArg (c * ·) (mul_comm _ _)
  · simp [h]

private theorem single_constant (L : (Torus q → ℂ) →ₗ[ℂ] ℂ) (h : Extracts L)
    (n : ℕ) (w : Weight α q) (c : ℂ) :
    L (fun Y ↦ finiteUpper C B Y n (AddMonoidAlgebra.single w c)) =
      ∑ s ∈ rootIndices C B n, (AddMonoidAlgebra.single w c).coeff (oppositeWeight C B s) := by
  have he : (fun Y ↦ finiteUpper C B Y n (AddMonoidAlgebra.single w c)) =
      ∑ s ∈ rootIndices C B n, if w.1 = (oppositeWeight C B s).1 then
        c • (fun Y ↦ torusPower Y (w.2 - (oppositeWeight C B s).2)) else 0 := by
    funext Y
    simp only [finiteUpper,AddMonoidAlgebra.liftNC_single,AddMonoidHom.id_apply,
      finiteRow,prod_univ_sum,sum_mul,mul_sum,Finset.sum_apply]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [root_term,ite_apply]
    rfl
  rw [he,map_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases hu : w.1 = (oppositeWeight C B s).1 <;>
    simp [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Prod.ext_iff,hu,h _,sub_eq_zero]

theorem constant_stable (L : (Torus q → ℂ) →ₗ[ℂ] ℂ) (h : Extracts L) (F : Formal α q) :
    ∀ᶠ n : ℕ in atTop, L (fun Y ↦ finiteUpper C B Y n F) = rootPartition C B F := by
  filter_upwards [rootPartition_stable C B F] with n hn
  rw [← hn]
  clear hn
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp; exact L.map_zero
  | single w c => exact single_constant C B L h n w c
  | add x y hx hy =>
    simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,sum_add_distrib]
    exact (L.map_add _ _).trans (congrArg₂ (· + ·) hx hy)

end Upq.Aq.Pf.Refine
end
