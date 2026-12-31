import Upq.Aq.IsotropicBasis

/-! # The compact algebra and the stabilizer of the isotropic lines span the Lie algebra -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Axial
variable (a : Axial p q h) (G : UnitaryPair p q)

abbrev upper (i : Fin q) : Index p q := .inl (a (.inl i))
abbrev extra (k : Fin h) : Index p q := .inl (a (.inr k))
abbrev E (G : UnitaryPair p q) (i j : Index p q) :=
  G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j)

theorem xx (i j : Fin q) :
    a.root G (pos i) (pos j) = (2:ℂ)⁻¹ •
      (E G (a.upper i) (a.upper j) + E G (a.upper i) (.inr j) +
        E G (.inr i) (a.upper j) + E G (.inr i) (.inr j)) := by
  simp only [root,matrix,dual,vector,vecMulVec_smul,add_vecMulVec,vecMulVec_add,
    std,← single_eq_single_vecMulVec_single,map_smul,map_add]
  simp only [E,upper,UnitaryMatrixCoordinates.generatorUnit]
  congr 1
  abel

theorem yy (i j : Fin q) :
    a.root G (neg i) (neg j) = (2:ℂ)⁻¹ •
      (E G (a.upper i) (a.upper j) - E G (a.upper i) (.inr j) -
        E G (.inr i) (a.upper j) + E G (.inr i) (.inr j)) := by
  simp only [root,matrix,dual,vector,vecMulVec_smul,sub_vecMulVec,vecMulVec_sub,
    std,← single_eq_single_vecMulVec_single,map_smul,map_sub]
  simp only [E,upper,UnitaryMatrixCoordinates.generatorUnit]
  congr 1
  abel

theorem xy (i j : Fin q) :
    a.root G (pos i) (neg j) = (2:ℂ)⁻¹ •
      (E G (a.upper i) (a.upper j) - E G (a.upper i) (.inr j) +
        E G (.inr i) (a.upper j) - E G (.inr i) (.inr j)) := by
  simp only [root,matrix,dual,vector,vecMulVec_smul,add_vecMulVec,vecMulVec_sub,
    std,← single_eq_single_vecMulVec_single,map_smul,map_sub,map_add]
  simp only [E,upper,UnitaryMatrixCoordinates.generatorUnit]
  congr 1
  abel

theorem x_extra (i : Fin q) (k : Fin h) :
    a.root G (pos i) (rest k) =
      E G (a.upper i) (a.extra k) + E G (.inr i) (a.extra k) := by
  simp only [root,matrix,dual,vector,add_vecMulVec,std,← single_eq_single_vecMulVec_single,map_add]
  rfl

theorem extra_y (k : Fin h) (j : Fin q) :
    a.root G (rest k) (neg j) = (2:ℂ)⁻¹ •
      (E G (a.extra k) (a.upper j) - E G (a.extra k) (.inr j)) := by
  simp only [root,matrix,dual,vector,vecMulVec_smul,vecMulVec_sub,
    std,← single_eq_single_vecMulVec_single,map_smul,map_sub]
  rfl

theorem extra_extra (k l : Fin h) :
    a.root G (rest k) (rest l) = E G (a.extra k) (a.extra l) := by
  simp only [root,matrix,dual,vector,std,← single_eq_single_vecMulVec_single]
  rfl

theorem paired_axis (i : Fin q) :
    E G (a.upper i) (a.upper i) + E G (.inr i) (.inr i) =
      a.root G (pos i) (pos i) + a.root G (neg i) (neg i) := by
  rw [xx,yy]
  module

private theorem mixed {f : G.g →ₗ[ℂ] V}
    (hk : ∀ i j, sign i = sign j → f (E G i j) = 0)
    (hr : ∀ i j, level σ i ≤ level σ j → f (root a G i j) = 0) (i j : Fin q) :
    f (E G (a.upper i) (.inr j)) = 0 ∧ f (E G (.inr i) (a.upper j)) = 0 := by
  have h₁ := hk (a.upper i) (a.upper j) rfl
  have h₂ := hk (.inr i) (.inr j) rfl
  have hn := hr (pos i) (neg j) (by simp only [level]; omega)
  rw [xy,map_smul,map_sub,map_add,map_sub,h₁,h₂,sub_zero,zero_sub,
    smul_eq_zero,or_iff_right (by norm_num : (2:ℂ)⁻¹ ≠ 0),neg_add_eq_zero] at hn
  have he : f (E G (a.upper i) (.inr j)) = 0 := by
    rcases le_total (σ.symm i) (σ.symm j) with h|h
    · have hh := hr (pos i) (pos j) (by simp only [level]; omega)
      rw [xx,map_smul,map_add,map_add,map_add,h₁,h₂,add_zero,zero_add,← hn,← two_smul ℂ,
        inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at hh
      exact hh
    · have hh := hr (neg i) (neg j) (by simp only [level]; omega)
      rw [yy,map_smul,map_add,map_sub,map_sub,h₁,h₂,add_zero,zero_sub,← hn,sub_eq_add_neg,
        ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),neg_eq_zero] at hh
      exact hh
  exact ⟨he,hn.symm.trans he⟩

theorem span {f : G.g →ₗ[ℂ] V}
    (hk : ∀ i j, sign i = sign j → f (E G i j) = 0)
    (hr : ∀ i j, level σ i ≤ level σ j → f (root a G i j) = 0) (z : G.g) : f z = 0 := by
  have he (i j : Index p q) : f (E G i j) = 0 := by
    rcases i with i|i <;> rcases j with j|j
    · exact hk _ _ rfl
    · obtain ⟨k|k,rfl⟩ := a.surjective i
      · exact (mixed a G hk hr k j).1
      have hh := hr (rest k) (neg j) (by simp only [level]; omega)
      rw [extra_y,map_smul,map_sub,hk (a.extra k) (a.upper j) rfl,zero_sub,smul_eq_zero,
        or_iff_right (by norm_num : (2:ℂ)⁻¹ ≠ 0),neg_eq_zero] at hh
      exact hh
    · obtain ⟨k|k,rfl⟩ := a.surjective j
      · exact (mixed a G hk hr i k).2
      have hh := hr (pos i) (rest k) (by simp only [level]; omega)
      rw [x_extra,map_add,hk (a.upper i) (a.extra k) rfl,zero_add] at hh
      exact hh
    · exact hk _ _ rfl
  have hu (i j : Fin (p+q)) : f (G.coords.generatorUnit i j) = 0 := by
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Index p q ≃ _).surjective i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Index p q ≃ _).surjective j
    exact he _ _
  have hz : z = ∑ i, ∑ j, G.coords.lie z i j • G.coords.generatorUnit i j := by
    apply G.coords.lie.injective
    change G.coords.lie z = G.coords.lie (∑ i, ∑ j, G.coords.lie z i j • G.coords.generatorUnit i j)
    simp only [map_sum,map_smul,G.coords.lie_generatorUnit,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single (G.coords.lie z)
  rw [hz]
  simp only [map_sum,map_smul,hu,smul_zero,sum_const_zero]

end Axial

end Upq.Aq.Pf.Isotropic
end
