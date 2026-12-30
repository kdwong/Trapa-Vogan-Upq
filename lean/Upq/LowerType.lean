import Upq.Datum
import Upq.UpperTrapezoids

/-! # Compact types trivial on the upper factor -/

noncomputable section
open ClassicalFPP
namespace Upq
namespace Angular
variable {p n : ℕ}

def lowerType (p : ℕ) (γ : Weight n) : UnitaryWeight p n := ⟨0,fun j ↦ (γ j : ℝ)⟩

theorem lower_dominant {γ : Weight n} (h : Antitone γ) :
    (lowerType p γ).IsDominantIntegral :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ _ hij ↦ Int.cast_le.mpr (h hij),
    fun _ ↦ ⟨0,Int.cast_zero.symm⟩, fun j ↦ ⟨γ j,rfl⟩⟩

def dominantLower (p : ℕ) {γ : Weight n} (h : Antitone γ) : Dominant p n :=
  ⟨lowerType p γ,lower_dominant h⟩

theorem lower_first {γ δ : Weight n} (h : First γ δ) :
    ∃ i j, i < j ∧ lowerType p δ = lower (lowerType p γ) i j := by
  obtain ⟨_,i,j,hij,rfl⟩ := h
  refine ⟨i,j,hij,?_⟩
  unfold lowerType lower
  congr 1
  funext k
  simp only [move,Pi.sub_apply,Pi.add_apply,box,Int.cast_sub,Int.cast_add]
  split_ifs <;> simp

end Angular
namespace Datum
open Angular
variable (D : Datum)

theorem lower_type (μ : D.Weight) (hμ : D.UpperFixed μ) :
    ∃ γ : Angular.Weight D.q, Antitone γ ∧ μ.val = lowerType D.p γ := by
  choose γ hγ using μ.property.2.2.2
  refine ⟨γ,?_,?_⟩
  · intro i j hij
    have h := μ.property.2.1 hij
    rw [hγ,hγ] at h
    exact Int.cast_le.mp h
  · exact congrArg₂ UnitaryWeight.mk (funext hμ) (funext hγ)

theorem lower_parameters (hz : D.InRange) :
    ∃ γ : Angular.Weight D.q, ∃ B : UpperBlocks D.p γ (staircase (D.p-D.q)),
      D.τ.val = lowerType D.p γ ∧ (∀ i, |γ i| ≤ ((D.p-D.q : ℕ) : ℤ)) ∧
      D.τ.val.top = B.top ∧ D.τ.val.bottom = B.bottom ∧ B.residual = 0 := by
  obtain ⟨γ,ha,he⟩ := D.lower_type _ hz.1
  have hb (i) : |γ i| ≤ ((D.p-D.q : ℕ) : ℤ) := by
    have h := hz.2.2 i
    rw [he,← Nat.cast_sub hz.2.1] at h
    change |(γ i : ℝ)| ≤ _ at h
    exact_mod_cast h
  obtain ⟨B⟩ := UpperBlocks.exists_of_bound (show D.p = D.q + (D.p-D.q) by
    have := hz.2.1
    omega) ha hb
  refine ⟨γ,B,he,hb,funext fun i ↦ (hz.1 i).trans (B.top_eq hb i).symm,?_,funext B.residual_eq⟩
  rw [he]
  exact funext fun i ↦ (B.bottom_eq hb i).symm

end Datum
end Upq
