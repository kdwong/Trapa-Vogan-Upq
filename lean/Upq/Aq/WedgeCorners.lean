import Upq.Aq.IsotropicWedge

/-! # Matrix coefficients between exterior weight vectors -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

namespace InitialLines
variable {V β : Type} [AddCommGroup V] [Module ℂ V] {D : Units q h V}
  {b : Module.Basis β ℂ V} {r : β → AllSlots q h → ℂ}
  (hb : ∀ i t, D i i (b t) = r t i • b t)
  (hr : ∀ t i, r t i = 0 ∨ r t i = 1)
  (hD : TensorPair.MatrixUnits D)

include hb in
theorem coordinate (t : β) (i : AllSlots q h) (x : V) :
    b.coord t (D i i x) = r t i * b.coord t x := by
  suffices (b.coord t).comp (D i i) = r t i • b.coord t from
    LinearMap.congr_fun this x
  apply b.ext
  intro u
  by_cases he : t = u
  · subst u; simp [hb]
  simp [hb,Module.Basis.coord_apply,he]

include hb hr hD in
theorem entry {i j : AllSlots q h} (h : i ≠ j) (t u : β)
    (hc : b.coord t (D i j (b u)) ≠ 0) :
    r u i = 0 ∧ r u j = 1 ∧ r t i = 1 ∧ r t j = 0 := by
  have h₁ := congrArg (b.coord t) (hD i i i j (b u))
  have h₂ := congrArg (b.coord t) (hD j j i j (b u))
  simp only [hb,if_true,if_neg h,if_neg h.symm,map_sub,map_smul,map_zero,
    coordinate hb,smul_eq_mul] at h₁ h₂
  have hi : r t i = r u i + 1 := by
    apply mul_right_cancel₀ hc
    rw [add_mul,one_mul]
    simpa using sub_eq_iff_eq_add'.mp h₁
  have hj : r u j = r t j + 1 := by
    apply mul_right_cancel₀ hc
    linear_combination -h₂
  rcases hr u i with a|a <;> rcases hr t i with c|c <;>
    norm_num [a,c] at hi
  rcases hr u j with b'|b' <;> rcases hr t j with d|d <;>
    norm_num [b',d] at hj
  exact ⟨a,b',c,d⟩

end InitialLines
end Upq.Aq.Pf.Isotropic
end
