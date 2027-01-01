import Upq.GridComponents

/-! # The degree two parts of a noncompact oscillator operator -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

variable {f : Poly p q r s} {d : ℝ} {w : Index p q → ℝ}

theorem create_layer (hf : f ∈ layer p q r s d) (a b : Index r s) :
    create p q a b f ∈ layer p q r s (d+2) := by
  rw [create_apply]
  apply Submodule.sum_mem
  intro i _
  split
  · rw [layer,mem_weightedHomogeneousSubmodule] at hf ⊢
    have he := ((isWeightedHomogeneous_X (R := ℂ) (1 : Slot p q r s → ℝ) (i,a)).mul
      (isWeightedHomogeneous_X ℂ (1 : Slot p q r s → ℝ) (i,b))).mul hf
    simpa only [Pi.one_apply,one_add_one_eq_two,add_comm (2:ℝ)] using he
  · exact zero_mem _

theorem contract_layer (hf : f ∈ layer p q r s d) (a b : Index r s) :
    contract p q a b f ∈ layer p q r s (d-2) := by
  rw [contract_apply]
  apply Submodule.sum_mem
  intro i _
  split
  · rw [layer,mem_weightedHomogeneousSubmodule] at hf ⊢
    exact (hf.pderiv (n' := d-1) (i := (i,b)) (sub_add_cancel _ _)).pderiv
      (by rw [Pi.one_apply]; ring)
  · exact zero_mem _

/-- The actions in the two Lie algebras commute, so the highest
space for one group is stable under the other Lie algebra. -/
def Invariant (p q r s : ℕ) (M : Submodule ℂ (Poly p q r s)) : Prop :=
  ∀ a b : Index r s, sign a ≠ sign b → ∀ f ∈ M, cross p q a b f ∈ M

theorem cross_upper (hv : Invariant p q r s (upperRows r s w))
    (hf : f ∈ layer p q r s d) (hu : f ∈ upperRows r s w)
    {a b : Index r s} (hab : sign a ≠ sign b) :
    create p q a b f ∈ upperRows r s w ∧ contract p q b a f ∈ upperRows r s w := by
  have hh := hv a b hab f hu
  rw [cross,LinearMap.sub_apply] at hh
  suffices hc : create p q a b f ∈ upperRows r s w from
    ⟨hc,by simpa using Submodule.sub_mem (upperRows r s w) hc hh⟩
  by_cases hz : create p q a b f = 0
  · rw [hz]; exact zero_mem _
  obtain ⟨m,hm⟩ := support_nonempty.mpr hz
  have he := (mem_layer _ _).mp (create_layer hf a b) m hm
  have h := upper_component hh m.degree
  rwa [map_sub,component_eq (create_layer hf a b),component_eq (contract_layer hf b a),
    if_pos he.symm,if_neg (by linarith),sub_zero] at h

end Upq.Oscillator.Grid
end
