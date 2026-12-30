import ClassicalFPP.ProductPairEnvelopingActions
import ClassicalFPP.RationalCoinducedFiniteSupport

/-! Partial inducing evaluations on a product pair. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.RationalCoinduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {C D g h W : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [AddCommGroup W] [Module ℂ W]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

private theorem enveloping_lift_comp {V : Type u} [AddCommGroup V] [Module ℂ V]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (i : h →ₗ⁅ℂ⁆ g) :
    ρ (d.comp i) = (ρ d).comp (Umap i) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change ρ (d.comp i) (UniversalEnvelopingAlgebra.ι ℂ x) =
    ρ d (Umap i (UniversalEnvelopingAlgebra.ι ℂ x))
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply] <;> rfl

private abbrev factorCoinduced (p : LieSubalgebra ℂ g)
    {T : GKCoordinates D g} [T.Presentation] {Q : GKCoordinates D p} [Q.Presentation]
    (Z : Representations.{u} Q) (hT : EnvelopingCoaction.PreservesBracket T.adjoint) :
    Representations.{u} T := coinduced.{u,u,u} p Z hT

private theorem exists_partial_evaluation
    {T : GKCoordinates D g} [T.Presentation] (Y : Representations.{u} T) (hD : AlgebraicPointsSeparate D)
    (p : LieSubalgebra ℂ g) {Q : GKCoordinates D p} [Q.Presentation] (Z : Representations.{u} Q)
    (hT : EnvelopingCoaction.PreservesBracket T.adjoint)
    (ε : Y.V →ₗ[ℂ] (Z.V ⊗[ℂ] W))
    (hLie : ∀ (z : p) v, ε (Y.action (p.incl z) v) =
      TensorProduct.map (Z.action z) LinearMap.id (ε v))
    (hCompact : ∀ (k : D →ₐ[ℂ] ℂ) v, ε (atPoint k Y.coaction v) =
      TensorProduct.map (atPoint k Z.coaction) LinearMap.id (ε v))
    (B : Module.End ℂ Y.V) (hB : Y.Intertwines Y B) (φ : Module.Dual ℂ W) :
    ∃ F : Y.V →ₗ[ℂ] (factorCoinduced p Z hT).V, Y.Intertwines (factorCoinduced p Z hT) F ∧
      ∀ (a : U g) v, toEnveloping p Z hT (F v) a =
        LinearMap.tensorComponent φ (ε (B (ρ Y.action a v))) := by
  let f := (LinearMap.tensorComponent φ).comp (ε.comp B)
  have hf : Representations.IntertwinesRestriction p.incl LinearMap.id Y Z f := by
    refine ⟨?_, ?_⟩
    · intro z v
      change LinearMap.tensorComponent φ (ε (B (Y.action (p.incl z) v))) =
        Z.action z (LinearMap.tensorComponent φ (ε (B v)))
      have h := hB.1 (p.incl z) v
      change B (Y.action (p.incl z) v) = Y.action (p.incl z) (B v) at h
      rw [h, hLie, LinearMap.tensorComponent_map, LinearMap.comp_id]
    · symm
      apply colinear_of_algebraicPoints hD
      intro k v
      have hBk : atPoint k Y.coaction (B v) = B (atPoint k Y.coaction v) :=
        atPoint_natural k B hB.2.symm v
      change LinearMap.tensorComponent φ (ε (B (atPoint k Y.coaction v))) =
        atPoint k Z.coaction (LinearMap.tensorComponent φ (ε (B v)))
      rw [← hBk, hCompact, LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact exists_lift_with_enveloping_evaluation p Z hT Y f hf

variable {P : GKCoordinates C (g × h)} [P.Presentation] (X : Representations.{u} P)

section First

variable (T : GKCoordinates D g) [T.Presentation]
  (r : GKCoordinates.CompactRestriction P (leftProductPair (h := h) T))
  (hD : AlgebraicPointsSeparate D) (p : LieSubalgebra ℂ g) {Q : GKCoordinates D p} [Q.Presentation]
  (Z : Representations.{u} Q) (hT : EnvelopingCoaction.PreservesBracket T.adjoint)

local notation "Y" => leftProductPairRestriction T r X

include hD in
/-- An inducing evaluation equivariant for the first parabolic gives
a rational partial evaluation on the first coinduced factor. -/
theorem exists_left_partial_evaluation
    (ε : X.V →ₗ[ℂ] (Z.V ⊗[ℂ] W))
    (hLie : ∀ (z : p) v, ε ((Y).action (p.incl z) v) =
      TensorProduct.map (Z.action z) LinearMap.id (ε v))
    (hCompact : ∀ (k : D →ₐ[ℂ] ℂ) v, ε (atPoint k (Y).coaction v) =
      TensorProduct.map (atPoint k Z.coaction) LinearMap.id (ε v))
    (b : U h) (φ : Module.Dual ℂ W) :
    ∃ F : X.V →ₗ[ℂ] (factorCoinduced p Z hT).V, (Y).Intertwines (factorCoinduced p Z hT) F ∧
      ∀ (a : U g) v, toEnveloping p Z hT (F v) a =
        LinearMap.tensorComponent φ
          (ε (ρ X.action ((Umap (LieHom.inr ℂ g h) b) * (Umap (LieHom.inl ℂ g h) a)) v)) := by
  let B := ρ X.action (Umap (LieHom.inr ℂ g h) b)
  have hB : (Y).Intertwines (Y) B :=
    rightEnvelopingAction_intertwines_leftProductRestriction X T r hD b
  obtain ⟨F, hF, hEval⟩ := exists_partial_evaluation (Y) hD p Z hT ε hLie hCompact B hB φ
  have he : ρ (Y).action = (ρ X.action).comp (Umap (LieHom.inl ℂ g h)) :=
    enveloping_lift_comp X.action (LieHom.inl ℂ g h)
  refine ⟨F, hF, fun a v ↦ (hEval a v).trans ?_⟩
  rw [he, map_mul] <;> rfl

end First

section Second

variable (T : GKCoordinates D h) [T.Presentation]
  (r : GKCoordinates.CompactRestriction P (rightProductPair (g := g) T))
  (hD : AlgebraicPointsSeparate D) (p : LieSubalgebra ℂ h) {Q : GKCoordinates D p} [Q.Presentation]
  (Z : Representations.{u} Q) (hT : EnvelopingCoaction.PreservesBracket T.adjoint)

local notation "Y" => rightProductPairRestriction T r X

include hD in
/-- An inducing evaluation equivariant for the second parabolic gives
a rational partial evaluation on the second coinduced factor. -/
theorem exists_right_partial_evaluation
    (ε : X.V →ₗ[ℂ] (Z.V ⊗[ℂ] W))
    (hLie : ∀ (z : p) v, ε ((Y).action (p.incl z) v) =
      TensorProduct.map (Z.action z) LinearMap.id (ε v))
    (hCompact : ∀ (k : D →ₐ[ℂ] ℂ) v, ε (atPoint k (Y).coaction v) =
      TensorProduct.map (atPoint k Z.coaction) LinearMap.id (ε v))
    (b : U g) (φ : Module.Dual ℂ W) :
    ∃ F : X.V →ₗ[ℂ] (factorCoinduced p Z hT).V, (Y).Intertwines (factorCoinduced p Z hT) F ∧
      ∀ (a : U h) v, toEnveloping p Z hT (F v) a =
        LinearMap.tensorComponent φ
          (ε (ρ X.action ((Umap (LieHom.inl ℂ g h) b) * (Umap (LieHom.inr ℂ g h) a)) v)) := by
  let B := ρ X.action (Umap (LieHom.inl ℂ g h) b)
  have hB : (Y).Intertwines (Y) B :=
    leftEnvelopingAction_intertwines_rightProductRestriction X T r hD b
  obtain ⟨F, hF, hEval⟩ := exists_partial_evaluation (Y) hD p Z hT ε hLie hCompact B hB φ
  have he : ρ (Y).action = (ρ X.action).comp (Umap (LieHom.inr ℂ g h)) :=
    enveloping_lift_comp X.action (LieHom.inr ℂ g h)
  refine ⟨F, hF, fun a v ↦ (hEval a v).trans ?_⟩
  rw [he, map_mul] <;> rfl

end Second

section JointEvaluation

variable {D' I J : Type u} [CommRing D'] [HopfAlgebra ℂ D']

/-- A joint inducing evaluation with finite support has its values in
the tensor product of the two rational coinduced modules. The chosen
enveloping elements specify the evaluation coordinates of each factor. -/
theorem exists_joint_evaluation_tensor
    (T₁ : GKCoordinates D g) [T₁.Presentation] (T₂ : GKCoordinates D' h) [T₂.Presentation]
    (r₁ : GKCoordinates.CompactRestriction P (leftProductPair (h := h) T₁))
    (r₂ : GKCoordinates.CompactRestriction P (rightProductPair (g := g) T₂))
    (hD : AlgebraicPointsSeparate D) (hD' : AlgebraicPointsSeparate D')
    (p₁ : LieSubalgebra ℂ g) (p₂ : LieSubalgebra ℂ h)
    {Q₁ : GKCoordinates D p₁} [Q₁.Presentation] {Q₂ : GKCoordinates D' p₂} [Q₂.Presentation]
    (Z₁ : Representations.{u} Q₁) (Z₂ : Representations.{u} Q₂)
    (h₁ : EnvelopingCoaction.PreservesBracket T₁.adjoint)
    (h₂ : EnvelopingCoaction.PreservesBracket T₂.adjoint)
    (ε : X.V →ₗ[ℂ] (Z₁.V ⊗[ℂ] Z₂.V))
    (hL₁ : ∀ (z : p₁) v, ε (X.action ((z : g), 0) v) =
      TensorProduct.map (Z₁.action z) LinearMap.id (ε v))
    (hL₂ : ∀ (z : p₂) v, ε (X.action (0, (z : h)) v) =
      TensorProduct.map LinearMap.id (Z₂.action z) (ε v))
    (hK₁ : ∀ (k : D →ₐ[ℂ] ℂ) v, ε
          (atPoint k (leftProductPairRestriction T₁ r₁ X).coaction v) =
      TensorProduct.map (atPoint k Z₁.coaction) LinearMap.id (ε v))
    (hK₂ : ∀ (k : D' →ₐ[ℂ] ℂ) v, ε
          (atPoint k (rightProductPairRestriction T₂ r₂ X).coaction v) =
      TensorProduct.map LinearMap.id (atPoint k Z₂.coaction) (ε v))
    (m₁ : I → U g) (m₂ : J → U h)
    (f₁ : (factorCoinduced p₁ Z₁ h₁).V →ₗ[ℂ] (I →₀ Z₁.V))
    (f₂ : (factorCoinduced p₂ Z₂ h₂).V →ₗ[ℂ] (J →₀ Z₂.V))
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (he₁ : ∀ v a, f₁ v a = toEnveloping p₁ Z₁ h₁ v (m₁ a))
    (he₂ : ∀ v b, f₂ v b = toEnveloping p₂ Z₂ h₂ v (m₂ b))
    (v : X.V) (y : I × J →₀ Z₁.V ⊗[ℂ] Z₂.V)
    (hy : ∀ a b, y (a, b) = ε (ρ X.action
      ((Umap (LieHom.inr ℂ g h) (m₂ b)) * (Umap (LieHom.inl ℂ g h) (m₁ a))) v)) :
    ∃ t, finsuppTensorFinsupp ℂ ℂ Z₁.V Z₂.V I J (TensorProduct.map f₁ f₂ t) = y := by
  apply exists_tensor_of_partial_evaluations f₁ f₂ hf₁ hf₂ y
  · intro b φ
    obtain ⟨F, _, hF⟩ := exists_left_partial_evaluation X T₁ r₁ hD p₁ Z₁ h₁ ε hL₁ hK₁ (m₂ b) φ
    exact ⟨F v, fun a ↦ (he₁ (F v) a).trans ((hF (m₁ a) v).trans
      (congrArg (LinearMap.tensorComponent φ) (hy a b).symm))⟩
  · intro a φ
    let c := TensorProduct.comm ℂ Z₁.V Z₂.V
    let ε' := c.toLinearMap.comp ε
    have hL (z : p₂) (w : X.V) :
        ε' ((rightProductPairRestriction T₂ r₂ X).action (p₂.incl z) w) =
          TensorProduct.map (Z₂.action z) LinearMap.id (ε' w) := by
      change c (ε (X.action (0, (z : h)) w)) = _
      rw [hL₂]
      exact (TensorProduct.map_comm (Z₂.action z) LinearMap.id (ε w)).symm
    have hK (k : D' →ₐ[ℂ] ℂ) (w : X.V) :
        ε' (atPoint k (rightProductPairRestriction T₂ r₂ X).coaction w) =
          TensorProduct.map (atPoint k Z₂.coaction) LinearMap.id (ε' w) := by
      change c (ε (atPoint k (rightProductPairRestriction T₂ r₂ X).coaction w)) = _
      rw [hK₂]
      exact (TensorProduct.map_comm (atPoint k Z₂.coaction) LinearMap.id (ε w)).symm
    obtain ⟨F, _, hF⟩ := exists_right_partial_evaluation X T₂ r₂ hD' p₂ Z₂ h₂ ε' hL hK (m₁ a) φ
    refine ⟨F v, fun b ↦ (he₂ (F v) b).trans ((hF (m₂ b) v).trans ?_)⟩
    exact congrArg (fun q ↦ LinearMap.tensorComponent φ (c q))
      ((congrArg (fun u ↦ ε (ρ X.action u v)) (envelopingProductFactors_commute (m₁ a) (m₂ b)).eq).trans
        (hy a b).symm)

end JointEvaluation

end ClassicalFPP.RationalCoinduction
