import ClassicalFPP.ProductCompactRoots

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

/-- A linear map from a product carries the two indexed sums to the sum
indexed by their disjoint union. -/
theorem sum_of_sum_equiv {ι κ τ U V Z : Type*}
    [Fintype ι] [Fintype κ] [Fintype τ]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z]
    (E : (ι ⊕ κ) ≃ τ) (W : (U × V) →ₗ[ℂ] Z)
    (f : τ → Z) (a : ι → U) (b : κ → V)
    (h₁ : ∀ i, f (E (.inl i)) = W (a i, 0))
    (h₂ : ∀ j, f (E (.inr j)) = W (0, b j)) :
    ∑ t, f t = W (∑ i, a i, ∑ j, b j) := by
  classical
  let A := W.comp (LinearMap.inl ℂ U V)
  let B := W.comp (LinearMap.inr ℂ U V)
  have hE := E.sum_comp f
  rw [Fintype.sum_sum_type] at hE
  calc
    ∑ t, f t = (∑ i, f (E (.inl i))) + (∑ j, f (E (.inr j))) := hE.symm
    _ = (∑ i, A (a i)) + (∑ j, B (b j)) :=
      congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => h₁ i))
        (Finset.sum_congr rfl (fun j _ => h₂ j))
    _ = A (∑ i, a i) + B (∑ j, b j) :=
      congrArg₂ (· + ·) (map_sum A a Finset.univ).symm (map_sum B b Finset.univ).symm
    _ = W (∑ i, a i, ∑ j, b j) := by
      change W (∑ i, a i, 0) + W (0, ∑ j, b j) = W (∑ i, a i, ∑ j, b j)
      rw [← map_add]
      exact congrArg W (Prod.ext (add_zero _) (zero_add _))

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)
  (H : LieSubalgebra ℂ P.k) (J : LieSubalgebra ℂ Q.k)
  [H.IsCartanSubalgebra] [J.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open scoped Classical in
/-- The half-sum of positive compact roots of the original product is the
image of the two factor half-sums. -/
theorem productCompactRho (H₀ : H) (J₀ : J) :
    (1 / 2 : ℂ) • ∑ γ ∈ Finset.univ.filter
      (fun γ : (productCompactCartan P Q H J).root =>
        0 < (γ.val ((productCompactCartanEquiv P Q H J).symm (H₀, J₀))).re),
        γ.val.toLinear =
    productCompactWeightEquiv P Q H J
      ((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
        (fun α : H.root => 0 < (α.val H₀).re), α.val.toLinear,
       (1 / 2 : ℂ) • ∑ β ∈ Finset.univ.filter
        (fun β : J.root => 0 < (β.val J₀).re), β.val.toLinear) := by
  classical
  let E := productCompactRootEquiv P Q H J
  let F := productCompactCartanEquiv P Q H J
  let W := productCompactWeightEquiv P Q H J
  let z₀ := F.symm (H₀, J₀)
  let f (γ : (productCompactCartan P Q H J).root) :=
    if 0 < (γ.val z₀).re then γ.val.toLinear else 0
  let a (α : H.root) := if 0 < (α.val H₀).re then α.val.toLinear else 0
  let b (β : J.root) := if 0 < (β.val J₀).re then β.val.toLinear else 0
  let A := W.toLinearMap.comp (LinearMap.inl ℂ (Module.Dual ℂ H) (Module.Dual ℂ J))
  let B := W.toLinearMap.comp (LinearMap.inr ℂ (Module.Dual ℂ H) (Module.Dual ℂ J))
  have ha (α : H.root) : (E (.inl α)).val z₀ = α.val H₀ := by
    have he := LinearMap.congr_fun (productCompactRootEquiv_inl_toLinear P Q H J α) z₀
    change (E (.inl α)).val z₀ = α.val (F z₀).1 + 0 at he
    dsimp only [z₀] at he
    rw [F.apply_symm_apply, add_zero] at he
    exact he
  have hb (β : J.root) : (E (.inr β)).val z₀ = β.val J₀ := by
    have he := LinearMap.congr_fun (productCompactRootEquiv_inr_toLinear P Q H J β) z₀
    change (E (.inr β)).val z₀ = 0 + β.val (F z₀).2 at he
    dsimp only [z₀] at he
    rw [F.apply_symm_apply, zero_add] at he
    exact he
  have hf₁ (α : H.root) : f (E (.inl α)) = A (a α) := by
    dsimp only [f, a]
    rw [ha]
    split_ifs
    · exact productCompactRootEquiv_inl_toLinear P Q H J α
    · exact (map_zero A).symm
  have hf₂ (β : J.root) : f (E (.inr β)) = B (b β) := by
    dsimp only [f, b]
    rw [hb]
    split_ifs
    · exact productCompactRootEquiv_inr_toLinear P Q H J β
    · exact (map_zero B).symm
  have hsum := sum_of_sum_equiv E W.toLinearMap f a b hf₁ hf₂
  simp only [Finset.sum_filter]
  change (1 / 2 : ℂ) • (∑ γ, f γ) =
    W ((1 / 2 : ℂ) • (∑ α, a α), (1 / 2 : ℂ) • (∑ β, b β))
  rw [hsum]
  exact (W.map_smul (1 / 2 : ℂ) (∑ α, a α, ∑ β, b β)).symm

end ClassicalFPP
