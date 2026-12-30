import ClassicalFPP.SelectedReordering
import Mathlib.Topology.ContinuousOn

noncomputable section

namespace ClassicalFPP.SectionThree

open scoped Topology

/-- The Knapp--Stein cocycle identity and the adjoint identity for the
opposite sorting operator give congruence of the two long-operator forms.
The parabolics are associated, and all operators in the identities are
evaluated at the same regular parameter in a common compact realization.
The operator `A q p` has source `p` and target `q`.

The composition hypothesis is the specialization of Knapp--Stein,
Theorem 8.4. The pairing identity specifies the adjoint relation with
respect to the two opposite-induction pairings. -/
theorem opposite_forms_congr_of_knappStein
    {Par V : Type*} [AddCommGroup V] [Module ℂ V]
    (opposite : Par → Par) (p q : Par)
    (A : Par → Par → V →ₗ[ℂ] V)
    (hcomp : ∀ p₁ p₂ p₃, A p₃ p₁ = (A p₃ p₂).comp (A p₂ p₁))
    (B : Par → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hadj : ∀ x y, B p (A (opposite p) (opposite q) x) y = B q x (A q p y))
    (x y : V) :
    B p (A (opposite p) p x) y =
      B q (A (opposite q) q (A q p x)) (A q p y) := by
  rw [hcomp p q (opposite p), hcomp q (opposite q) (opposite p)]
  exact hadj (A (opposite q) q (A q p x)) y

/-- Congruence on regular parameters specializes at a point in their
closure. Only continuity of the two matrix coefficients at that point
is required. The sorting maps need not be invertible away from the point. -/
theorem form_congruence_at_closure_of_regular_parameters
    {T V W : Type*} [TopologicalSpace T] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (S : Set T) (t₀ : T) (ht₀ : t₀ ∈ closure S)
    (H : T → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (H' : T → W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (R : T → W →ₗ[ℂ] V)
    (hleft : ∀ x y, ContinuousAt (fun t ↦ H' t x y) t₀)
    (hright : ∀ x y, ContinuousAt (fun t ↦ H t (R t x) (R t y)) t₀)
    (hcong : ∀ t ∈ S, ∀ x y, H' t x y = H t (R t x) (R t y)) :
    ∀ x y, H' t₀ x y = H t₀ (R t₀ x) (R t₀ y) := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp ht₀
  intro x y
  have hl : Filter.Tendsto (fun t ↦ H' t x y) (𝓝[S] t₀) (𝓝 (H' t₀ x y)) :=
    (hleft x y).tendsto.mono_left nhdsWithin_le_nhds
  have hr : Filter.Tendsto (fun t ↦ H t (R t x) (R t y))
      (𝓝[S] t₀) (𝓝 (H t₀ (R t₀ x) (R t₀ y))) :=
    (hright x y).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq hl hr
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hcong t ht x y

/-- Equality of matrix coefficients extends from a dense set of regular
parameters to every parameter at which both sides are continuous. The
parameter space may have any dimension, so simultaneous equalities are allowed. -/
theorem form_congruence_of_dense_regular_parameters
    {T V W : Type*} [TopologicalSpace T] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (S : Set T) (hS : Dense S)
    (H : T → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (H' : T → W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (R : T → W →ₗ[ℂ] V)
    (hleft : ∀ x y, Continuous (fun t ↦ H' t x y))
    (hright : ∀ x y, Continuous (fun t ↦ H t (R t x) (R t y)))
    (hcong : ∀ t ∈ S, ∀ x y, H' t x y = H t (R t x) (R t y)) :
    ∀ t x y, H' t x y = H t (R t x) (R t y) := by
  intro t x y
  exact closure_minimal (fun s hs ↦ hcong s hs x y)
    (isClosed_eq (hleft x y) (hright x y)) (hS t)

/-- Lemma 3.11 at a possibly simultaneous equality of exponents: extend
the congruence to the parameter, then pass to the independently specified
nondegenerate quotients. -/
theorem selected_quotient_indices_at_limit
    {T V V' J J' : Type*} [TopologicalSpace T]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup J] [Module ℂ J] [AddCommGroup J'] [Module ℂ J']
    [Module ℝ J] [IsScalarTower ℝ ℂ J] [Module ℝ J'] [IsScalarTower ℝ ℂ J']
    (S : Set T) (hS : Dense S) (t₀ : T)
    (h : T → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (h' : T → V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ)
    (R : T → V' ≃ₗ[ℂ] V)
    (hleft : ∀ x y, Continuous (fun t ↦ h' t x y))
    (hright : ∀ x y, Continuous (fun t ↦ h t (R t x) (R t y)))
    (hcong : ∀ t ∈ S, ∀ x y, h' t x y = h t (R t x) (R t y))
    (q : V →ₗ[ℂ] J) (q' : V' →ₗ[ℂ] J')
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hpull : ∀ x y, h t₀ x y = H (q x) (q y))
    (hpull' : ∀ x y, h' t₀ x y = H' (q' x) (q' y)) :
    let Q := (hermitianRealPart H).toQuadraticMap
    let Q' := (hermitianRealPart H').toQuadraticMap
    ∃ E : J' ≃ₗ[ℂ] J, (∀ x, E (q' x) = q (R t₀ x)) ∧
      (∀ x y, H' x y = H (E x) (E y)) ∧ Module.finrank ℂ J' = Module.finrank ℂ J ∧
      sigPos Q' = sigPos Q ∧ sigNeg Q' = sigNeg Q := by
  apply selected_quotient_indices_of_reordering (R t₀) q q' hq hq' H H' hH hH'
  intro x y
  rw [← hpull', ← hpull]
  exact form_congruence_of_dense_regular_parameters S hS h h'
    (fun t ↦ (R t).toLinearMap) hleft hright hcong t₀ x y

/-- The specialization in Lemma 3.11 on the specified compact space.
Invertibility is required only on this space at the chosen parameter;
no isomorphism of the whole induced module is assumed there. -/
theorem selected_quotient_indices_at_regular_limit
    {T V V' J J' : Type*} [TopologicalSpace T]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup J] [Module ℂ J] [AddCommGroup J'] [Module ℂ J']
    [Module ℝ J] [IsScalarTower ℝ ℂ J] [Module ℝ J'] [IsScalarTower ℝ ℂ J']
    (S : Set T) (t₀ : T) (ht₀ : t₀ ∈ closure S)
    (h : T → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (h' : T → V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ)
    (R : T → V' →ₗ[ℂ] V) (R₀ : V' ≃ₗ[ℂ] V) (hR₀ : R t₀ = R₀.toLinearMap)
    (hleft : ∀ x y, ContinuousAt (fun t ↦ h' t x y) t₀)
    (hright : ∀ x y, ContinuousAt (fun t ↦ h t (R t x) (R t y)) t₀)
    (hcong : ∀ t ∈ S, ∀ x y, h' t x y = h t (R t x) (R t y))
    (q : V →ₗ[ℂ] J) (q' : V' →ₗ[ℂ] J')
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hpull : ∀ x y, h t₀ x y = H (q x) (q y))
    (hpull' : ∀ x y, h' t₀ x y = H' (q' x) (q' y)) :
    let Q := (hermitianRealPart H).toQuadraticMap
    let Q' := (hermitianRealPart H').toQuadraticMap
    ∃ E : J' ≃ₗ[ℂ] J, (∀ x, E (q' x) = q (R₀ x)) ∧
      (∀ x y, H' x y = H (E x) (E y)) ∧ Module.finrank ℂ J' = Module.finrank ℂ J ∧
      sigPos Q' = sigPos Q ∧ sigNeg Q' = sigNeg Q := by
  apply selected_quotient_indices_of_reordering R₀ q q' hq hq' H H' hH hH'
  intro x y
  rw [← hpull', ← hpull]
  have he := form_congruence_at_closure_of_regular_parameters
    S t₀ ht₀ h h' R hleft hright hcong x y
  simpa only [hR₀, LinearEquiv.coe_coe] using he

end ClassicalFPP.SectionThree
