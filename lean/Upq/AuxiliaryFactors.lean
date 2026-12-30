import Upq.AuxiliaryCoordinates
import Upq.FrontOrientation

/-! # The two triangular factors on a single auxiliary space -/

noncomputable section
open LinearMap Finset
namespace Upq.Angular.Order
variable {n : ℕ} {L : Space n} (A : Order n) (hl : L.Rational) (c : ℤ)

theorem topFactor_component (i j : Fin n) (x : A.coeff L) (h : ¬A.earlier j i) :
    L.component j (A.topFactor hl c (A.coord L i x)).val =
      ((A.ν j + A.offset c j : ℝ):ℂ) • L.component j (A.coord L i x).val := by
  have he (k : Fin n) : (if A.earlier j k then
      L.E k j (L.component k (A.coord L i x).val) else 0) = 0 := by
    rw [coord_component]
    by_cases e : i = k
    · subst k
      rw [if_neg h]
    · simp [e]
  rw [top_val,map_sub,map_smul,above_apply]
  simp only [he,sum_const_zero,add_zero,← sub_smul]
  congr 1
  unfold ν offset Row.radius Row.diameter γ Row.γ
  push_cast
  ring

theorem botFactor_component (i j : Fin n) (x : A.coeff L) (h : ¬A.earlier i j) :
    L.component j (A.botFactor hl c (A.coord L i x)).val =
      ((A.ν j - A.offset c j : ℝ):ℂ) • L.component j (A.coord L i x).val := by
  have he (k : Fin n) : (if A.earlier k j then
      L.E k j (L.component k (A.coord L i x).val) else 0) = 0 := by
    rw [coord_component]
    by_cases e : i = k
    · subst k
      rw [if_neg h]
    · simp [e]
  rw [bot_val,map_sub,map_smul,below_apply]
  simp only [he,sum_const_zero,add_zero,← sub_smul]
  congr 1
  unfold ν offset Row.radius Row.diameter γ Row.γ
  push_cast
  ring

theorem auxiliary_blocks : A.RadialBlocks (A.coord L) (A.topFactor hl c)
    (A.botFactor hl c) (A.weightCasimir hl c + 1) A.ν (A.offset c) := by
  refine ⟨A.coordinates L,A.factor_difference hl c,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i x
    apply Subtype.ext
    rw [coord_val,A.topFactor_component hl c i i x (A.not_earlier_self i),
      coord_component,if_pos rfl,map_smul,Submodule.coe_smul,coord_val]
  · intro i j h x
    apply Subtype.ext
    have hn : i ≠ j := fun he ↦ A.not_earlier_self _ (he ▸ h)
    rw [coord_val,A.topFactor_component hl c i j x (earlier_asymm h),
      coord_component,if_neg hn,smul_zero,map_zero]
    rfl
  · intro i x
    apply Subtype.ext
    rw [coord_val,A.botFactor_component hl c i i x (A.not_earlier_self i),
      coord_component,if_pos rfl,map_smul,Submodule.coe_smul,coord_val]
  · intro i j h x
    apply Subtype.ext
    rw [reverse_earlier] at h
    have hn : i ≠ j := fun he ↦ A.not_earlier_self _ (he ▸ h)
    rw [coord_val,A.botFactor_component hl c i j x (earlier_asymm h),
      coord_component,if_neg hn,smul_zero,map_zero]
    rfl

end Upq.Angular.Order
