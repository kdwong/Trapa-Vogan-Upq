import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SelectedDetectingDimension
import ClassicalFPP.SelectedDeformationNegativity
import ClassicalFPP.RationalFirstLevel

noncomputable section

open Representation

namespace ClassicalFPP.SectionThree

universe w

/-- A central parameter displacement vanishes on the derived Levi algebra. -/
theorem central_twist_restriction_constant
    {L H : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup H] [Module ℂ H]
    (i : H →ₗ[ℂ] L) (ν z : L →ₗ[ℂ] ℂ) (hz : z.comp i = 0) (v : ℂ) :
    (ν + v • z).comp i = ν.comp i := by
  ext x
  have hx : z (i x) = 0 := LinearMap.congr_fun hz x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hx,
    smul_zero, add_zero]

/-- The full detecting isotypic space has constant dimension when the
intermediate multiplicity factor is fixed and the remaining factor is
injective on its image. The selected quotient is identified independently
with the image of the long operator by the supplied equivalence. -/
theorem selected_detecting_dimension_constant
    {K F T M N L : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup L] [Module ℂ L]
    {J : T → Type*} [∀ t, AddCommGroup (J t)] [∀ t, Module ℂ (J t)]
    (τ : Representation ℂ K F) [IsIrreducible τ] (η : ∀ t, Representation ℂ K (J t))
    (A : T → M →ₗ[ℂ] L) (B : M →ₗ[ℂ] N) (C : T → N →ₗ[ℂ] L)
    (e : ∀ t, (τ.IntertwiningMap (η t)) ≃ₗ[ℂ] (A t).range)
    (hA : ∀ t, A t = (C t).comp B) (hC : ∀ t, Set.InjOn (C t) B.range) :
    ∀ t, FiniteDimensional ℂ (isotypic τ (η t)) ∧
      Module.finrank ℂ (isotypic τ (η t)) =
        Module.finrank ℂ B.range * Module.finrank ℂ F := by
  intro t
  exact selected_detecting_dimension_of_restricted_factorization
    τ (η t) (A t) B (C t) (e t) (hA t) (hC t)

/-- A common nonzero real factor in the comparison of diagonal values
preserves indefiniteness. The sign of the common factor need not be chosen. -/
theorem indefiniteOn_of_scaled_embedding
    {J V : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup V] [Module ℂ V]
    (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (S : Submodule ℂ J) (T : Submodule ℂ V) (f : J →ₗ[ℂ] V) (c : ℝ)
    (hc : c ≠ 0) (hST : ∀ v ∈ S, f v ∈ T)
    (hform : ∀ v ∈ S, (H (f v) (f v)).re = c * (b v v).re)
    (hindef : IndefiniteOn b S) : IndefiniteOn H T := by
  obtain ⟨u, hu, v, hv, hp, hn⟩ := hindef
  rcases lt_or_gt_of_ne hc with hc | hc
  · refine ⟨f v, hST v hv, f u, hST u hu, ?_, ?_⟩
    · rw [hform v hv]
      exact mul_pos_of_neg_of_neg hc hn
    · rw [hform u hu]
      exact mul_neg_of_neg_of_pos hc hp
  · refine ⟨f u, hST u hu, f v, hST v hv, ?_, ?_⟩
    · rw [hform u hu]
      exact mul_pos hc hp
    · rw [hform v hv]
      exact mul_neg_of_pos_of_neg hc hn

/-- The two bottom-layer witnesses preserve opposite signs under a
common nonzero real comparison factor. Only their membership in the
specified target subspace is needed. -/
theorem indefiniteOn_of_scaled_witnesses
    {J V : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup V] [Module ℂ V]
    (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (f : J →ₗ[ℂ] V) (S : Submodule ℂ V) (c : ℝ) (hc : c ≠ 0)
    (u v : J) (hu : f u ∈ S) (hv : f v ∈ S)
    (hp : 0 < (b u u).re) (hn : (b v v).re < 0)
    (hformU : (H (f u) (f u)).re = c * (b u u).re)
    (hformT : (H (f v) (f v)).re = c * (b v v).re) : IndefiniteOn H S := by
  rcases lt_or_gt_of_ne hc with hc | hc
  · refine ⟨f v, hv, f u, hu, ?_, ?_⟩
    · rw [hformT]
      exact mul_pos_of_neg_of_neg hc hn
    · rw [hformU]
      exact mul_neg_of_neg_of_pos hc hp
  · refine ⟨f u, hu, f v, hv, ?_, ?_⟩
    · rw [hformU]
      exact mul_pos hc hp
    · rw [hformT]
      exact mul_neg_of_pos_of_neg hc hn

/-- The final first-level implication of Theorem 3.12. The bottom-layer
comparison is supplied on the two indicated isotypic spaces; Theorem 2.3
itself is neither proved nor changed here. -/
theorem first_level_indefinite_of_bottom_layer_witnesses
    {A₀ g₀ : Type w} {J : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [LieAlgebra.IsSemisimple ℝ g₀] 
    [AddCommGroup J] [Module ℂ J] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
    (X : Langlands.HarishChandra.HC.{w} ρX.pair) (D : CompactWeightData P) (H : ABPTV.InvariantHermitianForm (P := P) ρX X)
    (μ τ : CompactType A₀) (hμ : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction μ) (hτ : D.IsNeighbor μ τ)
    (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (U T : Submodule ℂ J) (f : J →ₗ[ℂ] X.obj.V)
    (hu : ∀ v ∈ U, f v ∈ μ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (ht : ∀ v ∈ T, f v ∈ τ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (c : ℝ) (hc : c ≠ 0)
    (hformU : ∀ v ∈ U, (H.toForm (f v) (f v)).re = c * (b v v).re)
    (hformT : ∀ v ∈ T, (H.toForm (f v) (f v)).re = c * (b v v).re)
    (hpositive : ∃ v ∈ U, 0 < (b v v).re)
    (hnegative : ∃ v ∈ T, (b v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρX D X) := by
  obtain ⟨u, hu', hp⟩ := hpositive
  obtain ⟨v, hv', hn⟩ := hnegative
  have humem := ABPTV.isotypic_le_firstLevel ρX X D hμ (Or.inl rfl) (hu u hu')
  have hvmem := ABPTV.isotypic_le_firstLevel ρX X D hμ (Or.inr hτ) (ht v hv')
  rcases lt_or_gt_of_ne hc with hc | hc
  · refine ⟨f v, hvmem, f u, humem, ?_, ?_⟩
    · rw [hformT v hv']
      exact mul_pos_of_neg_of_neg hc hn
    · rw [hformU u hu']
      exact mul_neg_of_neg_of_pos hc hp
  · refine ⟨f u, humem, f v, hvmem, ?_, ?_⟩
    · rw [hformU u hu']
      exact mul_pos hc hp
    · rw [hformT v hv']
      exact mul_neg_of_pos_of_neg hc hn

end ClassicalFPP.SectionThree
