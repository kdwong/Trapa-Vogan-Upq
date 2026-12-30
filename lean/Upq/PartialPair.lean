import Upq.DualContraction

/-! # Contraction over a subset of the coordinates -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace Space
variable (M) (e : Fin n → Fin m)

def subCup : M.V →ₗ[ℂ] (M.contragredient.subrank e).Bundle :=
  (M.contragredient.subrank e).assemble fun i ↦ M.insertAt (e i)

def subCap : (M.contragredient.subrank e).Bundle →ₗ[ℂ] M.V :=
  ∑ i, M.component (e i) ∘ₗ (M.contragredient.subrank e).component i

theorem subCup_apply (v : M.V) (i : Fin n) :
    (M.contragredient.subrank e).component i (M.subCup e v) = M.insertAt (e i) v := rfl

theorem subCap_apply (w : (M.contragredient.subrank e).Bundle) :
    M.subCap e w = ∑ i, M.component (e i) ((M.contragredient.subrank e).component i w) := by
  simp only [subCap,LinearMap.sum_apply,comp_apply]

theorem subCap_cup (v : M.V) : M.subCap e (M.subCup e v) = (n:ℂ) • v := by
  rw [subCap_apply]
  trans ∑ _i : Fin n, v
  · exact sum_congr rfl fun i _ ↦ by rw [subCup_apply,insert_apply,if_pos rfl]
  rw [sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

theorem subCup_inner (v : M.V) (w : (M.contragredient.subrank e).Bundle) :
    ⟪M.subCup e v,w⟫_ℂ = ⟪v,M.subCap e w⟫_ℂ := by
  rw [(M.contragredient.subrank e).bundle_inner,subCap_apply,inner_sum]
  apply sum_congr rfl
  intro i _
  rw [subCup_apply,M.bundle_inner]
  rw [sum_eq_single (e i),insert_apply,if_pos rfl]
  · intro j _ hj
    rw [insert_apply,if_neg hj.symm,inner_zero_left]
  · simp

theorem restrict_cup (v : M.V) : M.contragredient.restrictBundle e (M.cup v) = M.subCup e v := by
  apply (M.contragredient.subrank e).bundle_ext
  intro i
  rfl

end Space
end Upq.Angular
