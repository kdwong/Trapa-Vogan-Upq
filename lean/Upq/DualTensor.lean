import Upq.DefiningRational

/-! # Tensor product with the dual defining representation -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n}

theorem Rational.contragredient_integral (h : L.Rational) (x : L.Bundle) :
    x ∈ Submodule.span ℂ {v | ∃ γ, v ∈ L.contragredient.weight γ} := by
  rw [← L.decompose x]
  apply Submodule.sum_mem
  intro i _
  refine map_mem_of_span (L.insertAt i) (h.integral _) ?_
  rintro v ⟨γ,hγ⟩
  apply Submodule.subset_span
  refine ⟨γ-box i,?_⟩
  intro j
  apply L.bundle_ext
  intro k
  rw [contragredient_apply,map_smul,L.insert_apply,L.insert_apply]
  by_cases he : i = k
  · subst k
    rw [if_pos rfl,hγ j]
    by_cases hj : j = i <;> simp [hj,box,sub_smul]
  · by_cases hj : j = k <;> simp [hj,he]

theorem Rational.contragredient_hermitian (h : L.Rational) (i j : Fin n) (x y : L.Bundle) :
    ⟪L.contragredient.E i j x,y⟫_ℂ = ⟪x,L.contragredient.E j i y⟫_ℂ := by
  rw [L.bundle_inner,L.bundle_inner]
  have left (a : Fin n) :
      ⟪L.component a (L.contragredient.E i j x),L.component a y⟫_ℂ =
      ⟪L.component a x,L.E j i (L.component a y)⟫_ℂ -
        if j = a then ⟪L.component i x,L.component a y⟫_ℂ else 0 := by
    rw [contragredient_apply,inner_sub_left,h.hermitian]
    split <;> simp
  have right (a : Fin n) :
      ⟪L.component a x,L.component a (L.contragredient.E j i y)⟫_ℂ =
      ⟪L.component a x,L.E j i (L.component a y)⟫_ℂ -
        if i = a then ⟪L.component a x,L.component j y⟫_ℂ else 0 := by
    rw [contragredient_apply,inner_sub_right]
    split <;> simp
  rw [Finset.sum_congr rfl (fun a _ ↦ left a),Finset.sum_congr rfl (fun a _ ↦ right a)]
  simp [Finset.sum_sub_distrib]

theorem Rational.contragredient_bracket (h : L.Rational) (i j k l : Fin n) (x : L.Bundle) :
    L.contragredient.E i j (L.contragredient.E k l x) - L.contragredient.E k l (L.contragredient.E i j x) =
      (if j = k then L.contragredient.E i l x else 0) -
      (if i = l then L.contragredient.E k j x else 0) := by
  apply L.bundle_ext
  intro a
  rw [map_sub,map_sub,contragredient_apply,contragredient_apply,contragredient_apply,contragredient_apply,
    contragredient_apply,contragredient_apply,map_sub,map_sub]
  have he := h.bracket i j k l (L.component a x)
  rw [sub_eq_iff_eq_add.mp he]
  by_cases hj : j = k <;> by_cases hi : i = l <;>
    simp only [hj,hi,if_false,if_true,map_zero] <;>
    try rw [contragredient_apply]
  all_goals try rw [contragredient_apply]
  all_goals split_ifs <;> subst_vars <;> (try contradiction) <;> (try simp only [map_zero]) <;> abel

theorem Rational.contragredient (h : L.Rational) : L.contragredient.Rational :=
  ⟨h.contragredient_bracket,h.contragredient_hermitian,h.contragredient_integral⟩

end Upq.Angular.Space
