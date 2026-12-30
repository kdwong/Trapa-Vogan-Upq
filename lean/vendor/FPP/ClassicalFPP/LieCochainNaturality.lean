import ClassicalFPP.LieCochainDifferential

noncomputable section

namespace ClassicalFPP.LieCochain

open AlternatingMap

variable {W₁ W₂ V₁ V₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] {n : ℕ}

/-- The Chevalley–Eilenberg differential commutes with pullback of arguments and
postcomposition on coefficients, provided the action is respected on the values of the cochain. -/
theorem differential_natural_on
    (ρ₁ : W₁ →ₗ[ℂ] Module.End ℂ V₁) (b₁ : W₁ →ₗ[ℂ] W₁ →ₗ[ℂ] W₁)
    (ρ₂ : W₂ →ₗ[ℂ] Module.End ℂ V₂) (b₂ : W₂ →ₗ[ℂ] W₂ →ₗ[ℂ] W₂)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (r : W₁ →ₗ[ℂ] W₂) (c : V₂ →ₗ[ℂ] V₁)
    (hb : ∀ x y, r (b₁ x y) = b₂ (r x) (r y))
    (f : Cochain W₂ V₂ n)
    (hρ : ∀ (x : W₁) (v : Fin n → W₁),
      c (ρ₂ (r x) (f (fun i ↦ r (v i)))) = ρ₁ x (c (f (fun i ↦ r (v i))))) :
    c.compAlternatingMap ((differential ρ₂ b₂ n f).compLinearMap r) =
      differential ρ₁ b₁ n (c.compAlternatingMap (f.compLinearMap r)) := by
  apply AlternatingMap.ext
  intro v
  have ha : c (actionDifferential ρ₂ f (fun i ↦ r (v i))) =
      actionDifferential ρ₁ (c.compAlternatingMap (f.compLinearMap r)) v := by
    simp only [actionDifferential_apply, map_sum, map_zsmul, LinearMap.compAlternatingMap_apply,
      compLinearMap_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z ↦ (-1 : ℤ) ^ (i : ℕ) • z) (hρ (v i) (i.removeNth v))
  cases n with
  | zero => exact ha
  | succ n =>
    change c (actionDifferential ρ₂ f _ - bracketDifferential b₂ f _) =
      actionDifferential ρ₁ (c.compAlternatingMap (f.compLinearMap r)) v -
        bracketDifferential b₁ (c.compAlternatingMap (f.compLinearMap r)) v
    rw [map_sub, ha]
    have hcons (x : W₁) (w : Fin n → W₁) :
        (fun i ↦ r (Matrix.vecCons x w i)) =
          Matrix.vecCons (r x) (fun i ↦ r (w i)) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    simp only [bracketDifferential_apply b₁ h₁, bracketDifferential_apply b₂ h₂,
      LinearMap.compAlternatingMap_apply, compLinearMap_apply, map_sum, map_zsmul,
      hcons, hb, Fin.removeNth]
    rfl

/-- The Chevalley–Eilenberg differential commutes with pullback of arguments and
postcomposition on coefficients, for maps respecting bracket and action. -/
theorem differential_natural
    (ρ₁ : W₁ →ₗ[ℂ] Module.End ℂ V₁) (b₁ : W₁ →ₗ[ℂ] W₁ →ₗ[ℂ] W₁)
    (ρ₂ : W₂ →ₗ[ℂ] Module.End ℂ V₂) (b₂ : W₂ →ₗ[ℂ] W₂ →ₗ[ℂ] W₂)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (r : W₁ →ₗ[ℂ] W₂) (c : V₂ →ₗ[ℂ] V₁)
    (hb : ∀ x y, r (b₁ x y) = b₂ (r x) (r y))
    (hρ : ∀ x v, c (ρ₂ (r x) v) = ρ₁ x (c v)) (f : Cochain W₂ V₂ n) :
    c.compAlternatingMap ((differential ρ₂ b₂ n f).compLinearMap r) =
      differential ρ₁ b₁ n (c.compAlternatingMap (f.compLinearMap r)) :=
  differential_natural_on ρ₁ b₁ ρ₂ b₂ h₁ h₂ r c hb f (fun x _ ↦ hρ x _)

end ClassicalFPP.LieCochain
