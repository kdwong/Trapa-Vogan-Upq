import ClassicalFPP.AlgebraicCohomology

/-! Independence of the presentation of the algebraic group.

The two modules have the same underlying vector space, Lie action and rational
coaction. The comparison applies to arbitrary modules, including injectives. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u
variable {A B g h : Type*} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P P' : GKCoordinates A g} [R : P.Presentation] [S : P'.Presentation]

/-- Read the action of the compact group in the second presentation of the same pair. -/
abbrev changePresentation (X : Representations.{u} P) (a₀ : P = P') :
    Representations.{u} P' :=
  ofCoefficients (P := P') X.V X.action X.coaction
    ((P'.compatible_iff X.coaction X.action).mpr
      (a₀ ▸ (P.compatible_iff X.coaction X.action).mp X.compatible : P'.Equations X.coaction X.action))

variable (a₀ : P = P') (X : Representations.{u} P)

@[simp] theorem coaction_changePresentation :
    (X.changePresentation a₀).coaction = X.coaction :=
  coaction_ofCoefficients _ _ _ _

@[simp] theorem coact_changePresentation :
    (X.changePresentation a₀).coact = X.coact :=
  by unfold coact; rw [coaction_changePresentation]

theorem changePresentation_hc :
    (X.changePresentation a₀).IsHarishChandra ↔ X.IsHarishChandra := by
  rw [isHarishChandra_iff, isHarishChandra_iff X, coaction_changePresentation]
  rfl

theorem changePresentation_irreducible :
    (X.changePresentation a₀).IsIrreducible ↔ X.IsIrreducible := by
  unfold IsIrreducible
  rw [coaction_changePresentation]
  rfl

theorem changePresentation_intertwines {Y : Representations.{u} P} {f : X.V →ₗ[ℂ] Y.V}
    (a : X.Intertwines Y f) : (X.changePresentation a₀).Intertwines (Y.changePresentation a₀) f := by
  refine ⟨a.1, ?_⟩
  rw [coact_changePresentation, coact_changePresentation]
  exact a.2

theorem changePresentation_injective (a : X.IsInjective) :
    (X.changePresentation a₀).IsInjective := by
  intro U V i f hi hinj hf
  have hi' := changePresentation_intertwines a₀.symm U hi
  have hf' : (U.changePresentation a₀.symm).Intertwines X f := by
    refine ⟨hf.1, ?_⟩
    have e := hf.2
    rw [coact_changePresentation] at e ⊢
    exact e
  obtain ⟨F,hF,e⟩ := a (U.changePresentation a₀.symm) (V.changePresentation a₀.symm) i f hi' hinj hf'
  refine ⟨F,⟨hF.1,?_⟩,e⟩
  have t := hF.2
  rw [coact_changePresentation] at t ⊢
  exact t

/-- The augmented complex, including its maps and exactness identities,
is unchanged on the underlying vector spaces. -/
def InjectiveResolution.changePresentation (I : InjectiveResolution X) :
    InjectiveResolution (X.changePresentation a₀) where
  term n := (I.term n).changePresentation a₀
  d := I.d
  intertwines n := changePresentation_intertwines a₀ _ (I.intertwines n)
  square_zero := I.square_zero
  augmentation := I.augmentation
  augmentation_intertwines := changePresentation_intertwines a₀ X I.augmentation_intertwines
  augmentation_injective := I.augmentation_injective
  exact_zero := I.exact_zero
  exact_succ := I.exact_succ
  injective n := changePresentation_injective a₀ _ (I.injective n)

section Coinduction
variable {Q Q' : GKCoordinates A h} [T : Q.Presentation] [U : Q'.Presentation]
  (a₁ : Q = Q') {j : h →ₗ⁅ℂ⁆ g} {Z : Representations.{u} Q}

/-- The same evaluation at $1$ exhibits the coinduced module in either presentation. -/
theorem changePresentation_coinduced (a : IsCoinduced j Z X) :
    IsCoinduced j (Z.changePresentation a₁) (X.changePresentation a₀) := by
  obtain ⟨e,he,univ⟩ := a
  refine ⟨e,⟨he.1,?_⟩,?_⟩
  · rw [coact_changePresentation, coact_changePresentation]
    exact he.2
  intro Y f hf
  have hf' : IntertwinesRestriction j LinearMap.id (Y.changePresentation a₀.symm) Z f := by
    refine ⟨hf.1, ?_⟩
    have t := hf.2
    rw [coact_changePresentation] at t ⊢
    exact t
  obtain ⟨F,⟨hF,hFe⟩,unique⟩ := univ (Y.changePresentation a₀.symm) f hf'
  refine ⟨F,⟨⟨hF.1,?_⟩,hFe⟩,?_⟩
  · have t := hF.2
    rw [coact_changePresentation] at t ⊢
    exact t
  rintro G ⟨hG,hGe⟩
  refine unique G ⟨⟨hG.1,?_⟩,hGe⟩
  have t := hG.2
  rw [coact_changePresentation] at t ⊢
  exact t
end Coinduction

section Zuckerman
variable {Q : GKCoordinates B g} [T : Q.Presentation] {r : B →ₗ[ℂ] A}
  {Y : Representations.{u} Q}

/-- The counit of the right adjoint to compact restriction is preserved. -/
theorem changePresentation_zuckerman {e : Y.V →ₗ[ℂ] X.V} (a : IsZuckerman r X Y e) :
    IsZuckerman r (X.changePresentation a₀) Y e := by
  refine ⟨⟨a.1.1,?_⟩,?_⟩
  · rw [coact_changePresentation]
    exact a.1.2
  intro Z f hf
  apply a.2 Z f
  refine ⟨hf.1, ?_⟩
  have t := hf.2
  rw [coact_changePresentation] at t
  exact t

theorem changePresentation_derivedZuckerman {n : ℕ} (a : IsDerivedZuckerman r n X Y) :
    IsDerivedZuckerman r n (X.changePresentation a₀) Y := by
  obtain ⟨I,J,e,he,hd,hY⟩ := a
  exact ⟨InjectiveResolution.changePresentation a₀ X I,J,e,
    fun i ↦ changePresentation_zuckerman a₀ _ (he i),hd,hY⟩

end Zuckerman
end ClassicalFPP.Representations
