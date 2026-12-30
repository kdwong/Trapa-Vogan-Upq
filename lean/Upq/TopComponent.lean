import Upq.FrontOrientation
import Upq.DominanceBox

/-! # When the first coordinate is one above the compact highest weight -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}
variable {γ δ : Weight (n+1)} {v : M.Bundle}

theorem Simple.zero_bound (hm : M.Simple δ) {y : M.V} (hy : y ∈ M.weight γ)
    (hne : y ≠ 0) : γ 0 ≤ δ 0 := by
  have h : Iic (0 : Fin (n+1)) = {0} := by
    ext i
    simp only [mem_Iic,mem_singleton]
    exact ⟨fun hi ↦ le_antisymm hi (Fin.zero_le i),fun hi ↦ hi.le⟩
  simpa [h] using External.dominance hm hy hne 0

theorem Simple.top_support (hm : M.Simple δ) (hb : δ 0 < γ 0)
    (hv : v ∈ M.defining.weight γ) {i : Fin (n+1)} (hi : i ≠ 0) :
    M.component i v = 0 := by
  by_contra hn
  have h := hm.zero_bound ((M.defining_weight _ _).mp hv i) hn
  simp [box,Ne.symm hi] at h
  exact hb.not_ge h

theorem Simple.top_term (hm : M.Simple δ) (hb : δ 0 < γ 0)
    (hv : v ∈ M.defining.weight γ) {i j : Fin (n+1)} (hij : i ≠ j) :
    M.E j i (M.component j v) = 0 := by
  by_cases hj : j = 0
  · subst j
    by_contra hn
    have h := hm.zero_bound
      (hm.rational.shift 0 i ((M.defining_weight _ _).mp hv 0)) hn
    simp [box,hij.symm] at h
    exact hb.not_ge h
  · rw [hm.top_support hb hv hj,map_zero]

end Upq.Angular.Space

namespace Upq.Angular.Order
variable {n : ℕ} {M : Space (n+1)} {A : Order (n+1)} {δ : Weight (n+1)}
  {v : M.Bundle}

theorem top_component (hm : M.Simple δ) (hb : δ 0 < A.γ 0)
    (hv : v ∈ M.defining.weight A.γ) (z : ℝ) :
    A.P M z v = (((z-(A.row 0).u) * (z-(A.row 0).v) : ℝ) : ℂ) • v := by
  have ht : A.T M z v = ((z:ℂ)-(A.row 0).v) • v := by
    apply M.bundle_ext
    intro i
    rw [← up_eq,up_apply,map_smul]
    have h (j : Fin (n+1)) : (if A.earlier i j then M.E j i (M.component j v) else 0) = 0 := by
      split
      · exact hm.top_term hb hv (by intro e; subst j; exact not_earlier_self A i (by assumption))
      · rfl
    rw [sum_eq_zero (fun j _ ↦ h j),sub_zero]
    by_cases hi : i = 0
    · subst i; rfl
    · rw [hm.top_support hb hv hi,smul_zero,smul_zero]
  have hu : A.U M z v = ((z:ℂ)-(A.row 0).u) • v := by
    apply M.bundle_ext
    intro i
    rw [← down_eq,down_apply,map_smul]
    have h (j : Fin (n+1)) : (if A.earlier j i then M.E j i (M.component j v) else 0) = 0 := by
      split
      · exact hm.top_term hb hv (by intro e; subst j; exact not_earlier_self A i (by assumption))
      · rfl
    rw [sum_eq_zero (fun j _ ↦ h j),sub_zero]
    by_cases hi : i = 0
    · subst i; rfl
    · rw [hm.top_support hb hv hi,smul_zero,smul_zero]
  rw [P,Module.End.mul_apply,ht,map_smul,hu,smul_smul,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_intCast,Complex.ofReal_intCast]
  congr 1
  ring

end Upq.Angular.Order
