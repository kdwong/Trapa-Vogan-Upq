import Upq.AuxiliarySpace
import Mathlib.Tactic.Abel

/-! # The compact differential on the tensor product with the defining representation -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} (L : Space n)

theorem bundle_inner (x y : L.Bundle) :
    ⟪x,y⟫_ℂ = ∑ i, ⟪L.component i x,L.component i y⟫_ℂ := PiLp.inner_apply x y

def insertAt (i : Fin n) : L.V →ₗ[ℂ] L.Bundle :=
  L.assemble (fun j ↦ if i = j then LinearMap.id else 0)

theorem insert_apply (i j : Fin n) (x : L.V) :
    L.component j (L.insertAt i x) = if i = j then x else 0 := by
  rw [insertAt,assemble_apply]
  split <;> rfl

theorem decompose (x : L.Bundle) : ∑ i, L.insertAt i (L.component i x) = x := by
  apply L.bundle_ext
  intro j
  simp [map_sum,insert_apply]

variable {L}

theorem Rational.defining_integral (h : L.Rational) (x : L.Bundle) :
    x ∈ Submodule.span ℂ {v | ∃ γ, v ∈ L.defining.weight γ} := by
  rw [← L.decompose x]
  apply Submodule.sum_mem
  intro i _
  refine map_mem_of_span (L.insertAt i) (h.integral _) ?_
  rintro v ⟨γ,hγ⟩
  apply Submodule.subset_span
  refine ⟨γ+box i,(L.defining_weight _ _).mpr ?_⟩
  intro j
  rw [L.insert_apply]
  split
  · subst j
    simpa using hγ
  · exact Submodule.zero_mem _

theorem Rational.defining_hermitian (h : L.Rational) (i j : Fin n) (x y : L.Bundle) :
    ⟪L.defining.E i j x,y⟫_ℂ = ⟪x,L.defining.E j i y⟫_ℂ := by
  rw [L.bundle_inner,L.bundle_inner]
  have left (a : Fin n) :
      ⟪L.component a (L.defining.E i j x),L.component a y⟫_ℂ =
      ⟪L.component a x,L.E j i (L.component a y)⟫_ℂ +
        if i = a then ⟪L.component j x,L.component a y⟫_ℂ else 0 := by
    rw [defining_apply,inner_add_left,h.hermitian]
    split <;> simp
  have right (a : Fin n) :
      ⟪L.component a x,L.component a (L.defining.E j i y)⟫_ℂ =
      ⟪L.component a x,L.E j i (L.component a y)⟫_ℂ +
        if j = a then ⟪L.component a x,L.component i y⟫_ℂ else 0 := by
    rw [defining_apply,inner_add_right]
    split <;> simp
  rw [Finset.sum_congr rfl (fun a _ ↦ left a),Finset.sum_congr rfl (fun a _ ↦ right a)]
  simp [Finset.sum_add_distrib]

theorem Rational.defining_bracket (h : L.Rational) (i j k l : Fin n) (x : L.Bundle) :
    L.defining.E i j (L.defining.E k l x) - L.defining.E k l (L.defining.E i j x) =
      (if j = k then L.defining.E i l x else 0) -
      (if i = l then L.defining.E k j x else 0) := by
  apply L.bundle_ext
  intro a
  rw [map_sub,map_sub,defining_apply,defining_apply,defining_apply,defining_apply,
    defining_apply,defining_apply,map_add,map_add]
  have he := h.bracket i j k l (L.component a x)
  rw [sub_eq_iff_eq_add.mp he]
  by_cases hj : j = k <;> by_cases hi : i = l <;>
    simp only [hj,hi,if_false,if_true,map_zero] <;>
    try rw [defining_apply]
  all_goals try rw [defining_apply]
  all_goals split_ifs <;> subst_vars <;> (try contradiction) <;> (try simp only [map_zero]) <;> abel

theorem Rational.defining (h : L.Rational) : L.defining.Rational :=
  ⟨h.defining_bracket,h.defining_hermitian,h.defining_integral⟩

end Upq.Angular.Space
