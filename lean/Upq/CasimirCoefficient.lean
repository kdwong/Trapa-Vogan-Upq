import Upq.Triangles
import Mathlib.Tactic.Abel

/-! # The linear coefficient of the polynomial, equation (33) -/

noncomputable section
namespace Upq.Angular.Order
open LinearMap Finset
variable {n : ℕ} (A : Order n) (L : Space n)

theorem casimir_apply (x : L.Bundle) (i : Fin n) :
    L.component i (omegaF L x) = ∑ j, L.E j i (L.component j x) := by
  rw [omegaF,Space.assemble_apply,LinearMap.sum_apply]
  rfl

theorem two_parts (x : L.Bundle) (i : Fin n) :
    (∑ j, if A.earlier j i then L.E j i (L.component j x) else 0) +
      (∑ j, if A.earlier i j then L.E j i (L.component j x) else 0) +
      L.E i i (L.component i x) = L.component i (omegaF L x) := by
  have he : L.E i i (L.component i x) =
      ∑ j, if i = j then L.E j i (L.component j x) else 0 := by simp
  rw [he,← sum_add_distrib,← sum_add_distrib,casimir_apply]
  apply sum_congr rfl
  intro j _
  unfold earlier
  rcases lt_trichotomy (A.σ.symm i) (A.σ.symm j) with h|h|h
  · simp [h,h.asymm,A.σ.symm.injective.ne_iff.mp h.ne]
  · rw [A.σ.symm.injective h]
    simp
  · simp [h,h.asymm,A.σ.symm.injective.ne_iff.mp h.ne']

theorem linear_coefficient (x : L.Bundle) (hx : x ∈ L.defining.weight A.γ) :
    (A.below L + A.above L) x = x + omegaF L x := by
  apply L.bundle_ext
  intro i
  have he := (L.mem_weight _ _).mp ((L.defining_weight A.γ x).mp hx i) i
  simp only [γ,Row.γ,box,Pi.sub_apply,ite_true,Int.cast_sub,Int.cast_add,Int.cast_one,
    sub_smul,add_smul,one_smul] at he
  rw [LinearMap.add_apply,map_add,below_apply,above_apply,map_add,← A.two_parts L,he]
  abel

end Upq.Angular.Order
