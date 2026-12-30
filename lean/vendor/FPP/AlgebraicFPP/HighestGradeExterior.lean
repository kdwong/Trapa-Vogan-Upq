import AlgebraicFPP.HighestGradeTensor
import ClassicalFPP.ExteriorGradingSpectrum

/-! The maximal real grade of an exterior coefficient in every degree. -/
noncomputable section
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule

open LieCochain

namespace HighestGrade
variable {V J : Type} [AddCommGroup V] [Module ℂ V] [Fintype J] [LinearOrder J]
  (A : Module.End ℂ V) (b : Module.Basis J ℂ V) (w : J → ℂ)
  (hw : ∀ i, A (b i) = w i • b i) (S : Finset J) (n : ℕ)

/-- In degree $n$ the wedge indexed by $S$ is zero by convention
if the cardinality of $S$ differs from $n$. -/
def wedge : ⋀[ℂ]^n V :=
  if h : S.card = n then b.exteriorPower n ⟨S,h⟩ else 0

include hw in
theorem wedge_eigen : exteriorAction A n (wedge b S n) =
    (∑ i ∈ S, w i) • wedge b S n := by
  by_cases h : S.card = n
  · rw [wedge,dif_pos h]
    exact exteriorAction_eigenbasis A b w hw n ⟨S,h⟩
  simp [wedge,h]

private theorem strict_sum (h₀ : ∀ i, (w i).re ≠ 0)
    (hS : S = Finset.univ.filter (fun i ↦ 0 < (w i).re))
    (T : Finset J) (hne : T ≠ S) : (∑ i ∈ T, w i).re < (∑ i ∈ S, w i).re := by
  rw [Complex.re_sum,Complex.re_sum]
  by_contra h
  let f (i : J) : ℝ :=
    (if i ∈ S then (w i).re else 0) - (if i ∈ T then (w i).re else 0)
  have hp (i : J) : i ∈ S ↔ 0 < (w i).re := by simp [hS]
  have hn (i : J) : 0 ≤ f i := by
    unfold f
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      split
      · exact le_of_eq (sub_self _).symm
      exact sub_nonneg.mpr ((hp i).mp hi).le
    rw [if_neg hi]
    split
    · exact sub_nonneg.mpr (le_of_not_gt (mt (hp i).mpr hi))
    simp
  have hs : ∑ i, f i ≤ 0 := by
    unfold f
    rw [Finset.sum_sub_distrib]
    simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact sub_nonpos.mpr (le_of_not_gt h)
  apply hne
  ext i
  have he := le_antisymm ((Finset.single_le_sum (fun j _ ↦ hn j)
    (Finset.mem_univ i)).trans hs) (hn i)
  by_cases ht : i ∈ T <;> by_cases hi : i ∈ S <;>
    simp [f,ht,hi,h₀] at he ⊢

include hw in
/-- The unique largest exterior grade is attained in the degree
equal to the number of positive directions. -/
theorem exterior (h₀ : ∀ i, (w i).re ≠ 0)
    (hS : S = Finset.univ.filter (fun i ↦ 0 < (w i).re)) :
    HighestGrade (exteriorAction A n) (∑ i ∈ S, w i) (wedge b S n) := by
  refine ⟨wedge_eigen A b w hw S n,?_⟩
  intro U hu he y
  have h : Submodule.span ℂ (Set.range (b.exteriorPower n)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,rfl⟩
    by_cases ht : T.val = S
    · have hc : T.val.card = n := T.property
      rw [← ht,wedge,dif_pos hc] at hu
      exact hu
    exact he _ (strict_sum w S h₀ hS T.val ht) _ (exteriorAction_eigenbasis A b w hw n T)
  exact h (by rw [Module.Basis.span_eq]; exact Submodule.mem_top)

end HighestGrade

end ClassicalFPP
