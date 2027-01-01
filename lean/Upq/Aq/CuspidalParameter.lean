import Upq.Aq.CuspidalCartan
import Upq.Aq.CuspidalWeight

/-! # The weak Langlands parameter on the real inducing Levi -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Vogan.Data
open Angular Pf Pf.Isotropic
variable {p q : ℕ} {D : Data p q}

def realCharacter (γ : Weight q) (t : Fin q → ℝ) (κ : Weight (p-q)) :
    AllSlots q (p-q) → ℝ
  | .inl (.inl i) => ((γ i : ℝ) + t i)/2
  | .inl (.inr i) => ((γ i : ℝ) - t i)/2
  | .inr i => (κ i : ℝ) + rho (p-q) i

/-- The Cartan identification, the differential of the genuine
character and the condition of type L for the parabolic opposite
to the one used in submodule induction. -/
structure Matches (D : Data p q) (δ : AllSlots q (p-q) ≃ D.Index)
    (γ : Weight q) (t : Fin q → ℝ) (κ : Weight (p-q)) : Prop where
  paired : ∀ i, δ (neg i) = D.reflect (δ (pos i))
  fixed : ∀ i, D.reflect (δ (rest i)) = δ (rest i)
  differential : ∀ i, D.gamma (δ i) = realCharacter (p := p) γ t κ i
  typeL : ∀ i j, D.gamma (δ j) < D.gamma (δ i) →
    D.gamma (D.reflect (δ i)) ≤ D.gamma (D.reflect (δ j)) → level 1 j < level 1 i

theorem circle_eq_lambda (x : D.Axis) : (D.circleWeight x : ℝ) / 2 = D.lambda x.1 := by
  rw [circleWeight,lambda,central,angular,D.trace_eq]
  push_cast
  ring

private theorem ordered (h : D.Standard) (e : Fin q ≃ D.Axis)
    (u : Fin (p-q) ≃ D.Extra) (he : Antitone (D.split ∘ e))
    {i j : AllSlots q (p-q)} (hij : level 1 i ≤ level 1 j) :
    D.radial (position e u j) ≤ D.radial (position e u i) := by
  have hz (x : D.Extra) : D.radial (D.middle x) = 0 := by
    have hh := D.reflected (D.middle x)
    rw [h.fixed x] at hh
    linarith
  have hp (x) : 0 ≤ D.split (e x) / 2 :=
    div_nonneg (h.split_nonnegative e x) (by norm_num)
  have ha {x y} (h : x ≤ y) : D.split (e y) / 2 ≤ D.split (e x) / 2 :=
    div_le_div_of_nonneg_right (he h) (by norm_num)
  have h1 : (1 : Perm (Fin q)).symm = Equiv.refl _ := rfl
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp only [Isotropic.level,h1,Equiv.refl_apply] at hij <;>
    simp only [position,D.reflected,D.radial_first,hz]
  all_goals first
    | exact le_rfl
    | exact ha (by omega)
    | exact neg_le_neg (ha (by omega))
    | exact hp _
    | exact neg_nonpos.mpr (hp _)
    | exact (neg_nonpos.mpr (hp _)).trans (hp _)
    | omega

theorem Standard.match_parameter (h : D.Standard) (hr : ∀ k, D.s k ≤ D.r k)
    (u : Fin (p-q) ≃ D.Extra) (e : Fin q ≃ D.Axis)
    (hu : StrictAnti fun i ↦ (u i).val) (he : Antitone (D.split ∘ e)) :
    D.Matches (Equiv.ofBijective _ (h.coordinates hr e u)) (D.circleWeight ∘ e)
      (-(D.split ∘ e)) (D.residualWeight u) := by
  refine ⟨fun _ ↦ rfl,fun i ↦ h.fixed (u i),?_,?_⟩
  · change ∀ i, D.gamma (position e u i) = _
    rintro ((i|i)|i)
    · rw [position,gamma,D.radial_first,realCharacter,Pi.neg_apply,
        Function.comp_apply,Function.comp_apply]
      change D.lambda (e i).1 - _ = _
      rw [← circle_eq_lambda (e i)]
      ring
    · rw [position,gamma,D.reflected,D.radial_first,realCharacter,Pi.neg_apply,
        Function.comp_apply,Function.comp_apply]
      change D.lambda (e i).1 - _ = _
      rw [← circle_eq_lambda (e i)]
      ring
    have hh := D.reflected (D.middle (u i))
    rw [h.fixed (u i)] at hh
    rw [position,gamma,realCharacter,← h.residual hr u hu]
    change D.lambda (u i).val - D.radial (D.middle (u i)) = _
    linarith
  intro i j h₁ h₂
  by_contra! hh
  have ht := ordered h e u he hh
  change D.gamma (position e u j) < D.gamma (position e u i) at h₁
  change D.gamma (D.reflect (position e u i)) ≤ D.gamma (D.reflect (position e u j)) at h₂
  rw [gamma,gamma,D.reflected,D.reflected] at h₂
  change D.lambda (position e u i).1 - -D.radial (position e u i) ≤
    D.lambda (position e u j).1 - -D.radial (position e u j) at h₂
  unfold gamma at h₁
  linarith

end Upq.Aq.Vogan.Data
end
