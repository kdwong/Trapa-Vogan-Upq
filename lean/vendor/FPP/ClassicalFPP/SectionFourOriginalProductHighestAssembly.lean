import ClassicalFPP.SectionFourOriginalProductHighestWeight
import ClassicalFPP.SectionFourRationalProductTangent
import ClassicalFPP.SectionFourUnitaryHighestDifferential
import ClassicalFPP.SectionFourContentLevelProductAxes
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- The group highest vector of an actual native unitary compact factor
satisfies the original native matrix equations on the same vector. -/
theorem originalNativeUnitaryCompact_highest_native_matrix
    (p q : ℕ) (a : ℝ) (ha : 0 < a)
    (τ : CompactType (compactFactorCoordinateAlgebra p q a))
    (ζ : UnitaryWeight p q)
    (hζ : (originalNativeUnitaryCompactCoordinates p q a ha).HasHighestWeight τ ζ) :
    ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧
      (∀ (Y : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (p + q) (compactFactorSignedLevel p q a)))
        (β : Fin (p + q) → ℂ),
        originalLeviNativeTangentMatrix (p + q) (compactFactorSignedLevel p q a) Y =
          Matrix.diagonal β →
        (letI := τ.action; coactComponent (tangentFunctional _ Y) v) =
          ((∑ i : Fin p, (ζ.top i : ℂ) * β (finSumFinEquiv (.inl i))) -
            ∑ j : Fin q, (ζ.bottom j : ℂ) * β (finSumFinEquiv (.inr j))) • v) ∧
      (∀ Y : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (p + q) (compactFactorSignedLevel p q a)),
        (∀ i j : Fin p, j ≤ i →
          originalLeviNativeTangentMatrix (p + q) (compactFactorSignedLevel p q a) Y
            (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = 0) →
        (∀ i j : Fin q, j ≤ i →
          originalLeviNativeTangentMatrix (p + q) (compactFactorSignedLevel p q a) Y
            (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inr i)) = 0) →
        (letI := τ.action; coactComponent (tangentFunctional _ Y) v) = 0) := by
  obtain ⟨v, hv, hD, hN⟩ := unitaryCompact_highestVector_differential
    (originalNativeUnitaryCompactCoordinates p q a ha) τ ζ hζ
  refine ⟨v, hv, ?_, ?_⟩
  · intro Y β hβ
    have hb := originalNativeUnitaryCompactCoordinates_tangent_blocks p q a ha Y
    have ht (i j : Fin p) := congrArg (fun M ↦ M i j) hb.1
    have hs (i j : Fin q) := congrArg (fun M ↦ M i j) hb.2
    dsimp only at ht hs
    have he := hD Y (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    · simpa only [ht, hs, hβ, Matrix.diagonal_apply_eq, mul_neg,
        Finset.sum_neg_distrib, sub_eq_add_neg, coactComponent_apply] using he
    · rw [ht, hβ]
      exact Matrix.diagonal_apply_ne _ (fun he ↦ hij (finSumFinEquiv.injective he |> Sum.inl_injective))
    · rw [hs, hβ]
      rw [Matrix.diagonal_apply_ne]
      · exact neg_zero
      · exact fun he ↦ hij (Sum.inr_injective (finSumFinEquiv.injective he)).symm
  · intro Y ht hs
    have hb := originalNativeUnitaryCompactCoordinates_tangent_blocks p q a ha Y
    apply hN Y
    · intro i j hij
      rw [show tangentFunctional _ Y
          ((originalNativeUnitaryCompactCoordinates p q a ha).topEntry i j) = _
        from congrArg (fun M ↦ M i j) hb.1]
      exact ht i j (le_of_not_gt hij)
    · intro i j hij
      rw [show tangentFunctional _ Y
          ((originalNativeUnitaryCompactCoordinates p q a ha).bottomEntry i j) = _
        from congrArg (fun M ↦ M i j) hb.2]
      change -originalLeviNativeTangentMatrix (p + q) (compactFactorSignedLevel p q a) Y
        (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inr i)) = 0
      rw [hs i j (le_of_not_gt hij), neg_zero]


section HighestTensor

variable {m U : Type*}

/-- Native Cartan and positive-matrix equations for a specified nonzero vector. -/
def OriginalNativeMatrixHighestVector {m : ℕ} {U : Type*}
    [AddCommGroup U] [Module ℂ U] (c : Fin m → ℝ)
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m c) U)
    (α : Fin m → ℂ) (v : U) : Prop :=
  v ≠ 0 ∧
    (∀ (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m c))
      (β : Fin m → ℂ), originalLeviNativeTangentMatrix m c Y = Matrix.diagonal β →
        (letI := d; coactComponent (tangentFunctional _ Y) v) = (∑ i, α i * β i) • v) ∧
    (∀ Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m c),
      (∀ i j : Fin m, j ≤ i → originalLeviNativeTangentMatrix m c Y i j = 0) →
        (letI := d; coactComponent (tangentFunctional _ Y) v) = 0)

/-- The signed block equations use upper triangular positive axes and
lower triangular negative axes in the original native phase. -/
def OriginalSignedBlockHighestVector {p q : ℕ} {U : Type*}
    [AddCommGroup U] [Module ℂ U] (c : Fin (p + q) → ℝ)
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (p + q) c) U)
    (α : Fin (p + q) → ℂ) (v : U) : Prop :=
  v ≠ 0 ∧
    (∀ (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (p + q) c))
      (β : Fin (p + q) → ℂ), originalLeviNativeTangentMatrix (p + q) c Y = Matrix.diagonal β →
        (letI := d; coactComponent (tangentFunctional _ Y) v) = (∑ i, α i * β i) • v) ∧
    (∀ Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (p + q) c),
      (∀ i j : Fin p, j ≤ i → originalLeviNativeTangentMatrix (p + q) c Y
        (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = 0) →
      (∀ i j : Fin q, j ≤ i → originalLeviNativeTangentMatrix (p + q) c Y
        (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inr i)) = 0) →
        (letI := d; coactComponent (tangentFunctional _ Y) v) = 0)

/-- Unfold a unitary compact weight in the original signed native axes. -/
def unitaryNativeWeightRow {p q : ℕ} (ζ : UnitaryWeight p q) : Fin (p + q) → ℂ :=
  Sum.elim (fun i ↦ (ζ.top i : ℂ)) (fun j ↦ -(ζ.bottom j : ℂ)) ∘ finSumFinEquiv.symm

theorem exists_originalSignedBlockHighestVector
    (p q : ℕ) (a : ℝ) (ha : 0 < a)
    (τ : CompactType (compactFactorCoordinateAlgebra p q a)) (ζ : UnitaryWeight p q)
    (hζ : (originalNativeUnitaryCompactCoordinates p q a ha).HasHighestWeight τ ζ) :
    ∃ v, OriginalSignedBlockHighestVector (p := p) (q := q)
      (compactFactorSignedLevel p q a) τ.action (unitaryNativeWeightRow ζ) v := by
  obtain ⟨v, hv, hD, hN⟩ := originalNativeUnitaryCompact_highest_native_matrix p q a ha τ ζ hζ
  refine ⟨v, hv, ?_, hN⟩
  intro Y β hβ
  have he := hD Y β hβ
  have hs : (∑ i, unitaryNativeWeightRow ζ i * β i) =
      (∑ i : Fin p, (ζ.top i : ℂ) * β (finSumFinEquiv (.inl i))) -
      ∑ j : Fin q, (ζ.bottom j : ℂ) * β (finSumFinEquiv (.inr j)) := by
    rw [← finSumFinEquiv.sum_comp (fun i ↦ unitaryNativeWeightRow ζ i * β i)]
    simp [unitaryNativeWeightRow, Fintype.sum_sum_type, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hs]
  exact he

/-- The native unitary coordinate system for an equal signed grading,
transported along the stated equality of grading functions. -/
def originalGradingNativeUnitaryCompactCoordinates (p q : ℕ)
    (c : Fin (p + q) → ℝ) (a : ℝ) (ha : 0 < a)
    (hgrade : c = compactFactorSignedLevel p q a) :
    UnitaryCompactCoordinates (compactLeviCoordinateAlgebra (p + q) c) p q :=
  hgrade.symm ▸ originalNativeUnitaryCompactCoordinates p q a ha

theorem exists_originalSignedBlockHighestVector_of_grading
    (p q : ℕ) (c : Fin (p + q) → ℝ) (a : ℝ) (ha : 0 < a)
    (hgrade : c = compactFactorSignedLevel p q a)
    (τ : CompactType (compactLeviCoordinateAlgebra (p + q) c)) (ζ : UnitaryWeight p q)
    (hζ : (originalGradingNativeUnitaryCompactCoordinates p q c a ha hgrade).HasHighestWeight τ ζ) :
    ∃ v, OriginalSignedBlockHighestVector (p := p) (q := q) c τ.action
      (unitaryNativeWeightRow ζ) v := by
  subst c
  exact exists_originalSignedBlockHighestVector p q a ha τ ζ hζ

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalContentParabolic n μ hμ hc))

local notation "c" => signedContent μ
local notation "B₀" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

/-- The tensor of the specified factor highest vectors is an actual
highest vector of the original compact Levi, after the actual rational
tensor isomorphism. The only comparisons assumed are the two defining
matrix submatrix identities and the prescribed Cartan coordinates. -/
theorem originalContentCartan_product_highest
    {p q r : ℕ} (e : Fin n ≃ Fin (p + q) ⊕ Fin r)
    (f : (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
      compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr))) →ₐc[ℂ] B₀)
    (hpos : Monotone (fun i : Fin p ↦ e.symm (.inl (finSumFinEquiv (.inl i)))))
    (hneg : Antitone (fun i : Fin q ↦ e.symm (.inl (finSumFinEquiv (.inr i)))))
    (hrest : Monotone (fun i : Fin r ↦ e.symm (.inr i)))
    (hleft : ∀ Y : AlgebraicGroupLieAlgebra ℂ B₀,
      originalLeviNativeTangentMatrix (p + q) (c ∘ e.symm ∘ Sum.inl)
        (coordinateTangentMap (f.comp (productCoordinateInl
          (compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl))
          (compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr)))) Y) =
      (originalLeviNativeTangentMatrix n c Y).submatrix
        (fun i ↦ e.symm (.inl i)) (fun i ↦ e.symm (.inl i)))
    (hright : ∀ Y : AlgebraicGroupLieAlgebra ℂ B₀,
      originalLeviNativeTangentMatrix r (c ∘ e.symm ∘ Sum.inr)
        (coordinateTangentMap (f.comp (productCoordinateInr
          (compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl))
          (compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr)))) Y) =
      (originalLeviNativeTangentMatrix n c Y).submatrix
        (fun i ↦ e.symm (.inr i)) (fun i ↦ e.symm (.inr i)))
    (τ : CompactType (compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl)))
    (σ : CompactType (compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr)))
    (θ : LeviCompactType B₀) (ξ : C.Weight)
    (α : Fin (p + q) → ℂ) (η : Fin r → ℂ)
    (hξleft : ∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inl i)) = α i)
    (hξright : ∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inr i)) = η i)
    (v : Fin τ.dim → ℂ) (w : Fin σ.dim → ℂ)
    (hv : OriginalSignedBlockHighestVector (p := p) (q := q)
      (c ∘ e.symm ∘ Sum.inl) τ.action α v)
    (hw : OriginalNativeMatrixHighestVector (c ∘ e.symm ∘ Sum.inr) σ.action η w)
    (F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ))
    (hFinj : Function.Injective F)
    (hF : (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action f).coact = θ.action.coact.comp F) :
    C.IsLeviHighestWeight θ ξ := by
  let A₁ := compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl)
  let A₂ := compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr)
  let f₁ := f.comp (productCoordinateInl A₁ A₂)
  let f₂ := f.comp (productCoordinateInr A₁ A₂)
  have hOp (Y : AlgebraicGroupLieAlgebra ℂ B₀) :
      (letI := θ.action; coactComponent (tangentFunctional B₀ Y) (F (v ⊗ₜ[ℂ] w))) =
      F (((letI := τ.action; coactComponent (tangentFunctional _ (coordinateTangentMap f₁ Y)) v) ⊗ₜ[ℂ] w) +
        (v ⊗ₜ[ℂ] (letI := σ.action; coactComponent (tangentFunctional _ (coordinateTangentMap f₂ Y)) w))) := by
    rw [rationalLinearMap_tangent (transportedProductRationalTensor τ.action σ.action f)
      θ.action F hF Y (v ⊗ₜ[ℂ] w), transportedProductRationalTensor_tangent]
  have hne : F (v ⊗ₜ[ℂ] w) ≠ 0 := by
    intro he
    have he' := hFinj (he.trans F.map_zero.symm)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℂ hw.1
    have he'' := congrArg (LinearMap.tensorComponent ψ) he'
    exact hv.1 (by simpa only [LinearMap.tensorComponent_tmul, hψ, one_smul, map_zero] using he'')
  apply originalContentCartan_highest_of_native_matrix n μ hμ hc C θ ξ (F (v ⊗ₜ[ℂ] w)) hne
  · intro Y γ hγ
    have h₁ : originalLeviNativeTangentMatrix (p + q) (c ∘ e.symm ∘ Sum.inl)
        (coordinateTangentMap f₁ Y) = Matrix.diagonal (fun i ↦ γ (e.symm (.inl i))) := by
      rw [hleft Y, hγ]
      ext i j
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, e.symm.injective.eq_iff]
    have h₂ : originalLeviNativeTangentMatrix r (c ∘ e.symm ∘ Sum.inr)
        (coordinateTangentMap f₂ Y) = Matrix.diagonal (fun i ↦ γ (e.symm (.inr i))) := by
      rw [hright Y, hγ]
      ext i j
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, e.symm.injective.eq_iff]
    have hsum : (∑ i, α i * γ (e.symm (.inl i))) +
        (∑ i, η i * γ (e.symm (.inr i))) =
        ∑ i, originalNativeCompactWeightCoordinates n ξ i * γ i := by
      rw [← e.symm.sum_comp (fun i ↦ originalNativeCompactWeightCoordinates n ξ i * γ i)]
      simp only [Fintype.sum_sum_type, hξleft, hξright]
    change (letI := θ.action; coactComponent (tangentFunctional B₀ Y) (F (v ⊗ₜ[ℂ] w))) = _
    rw [hOp, hv.2.1 _ _ h₁, hw.2.1 _ _ h₂,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, map_smul, hsum]
  · intro Y hY
    have h₁ := hv.2.2 (coordinateTangentMap f₁ Y) (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    · have h₂ := hw.2.2 (coordinateTangentMap f₂ Y) (fun i j hij ↦ ?_)
      · change (letI := θ.action; coactComponent (tangentFunctional B₀ Y) (F (v ⊗ₜ[ℂ] w))) = 0
        exact (hOp Y).trans (by
          simp only [h₁, h₂, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero])
      · rw [hright Y]
        exact hY _ _ (hrest hij)
    · rw [hleft Y]
      exact hY _ _ (hpos hij)
    · rw [hleft Y]
      exact hY _ _ (hneg hij)

/-- On the actual selected content fibres the axis ordering and both
factor tangent comparisons follow from the actual product defining
matrix comparison. No additional root-order or tangent comparison is
required. -/
theorem originalContentCartan_contentLocal_product_highest (a : ℝ) (ha : 0 < a) :
    let e := contentLocalProductAxes c a ha
    ∀ (φ : B₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ]
      (compactLeviCoordinateAlgebra ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
        (c ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
       compactLeviCoordinateAlgebra (contentLocalComplementSet c a).card (c ∘ e.symm ∘ Sum.inr)))),
    originalCompactProductMatrixComparison n c e φ →
    ∀ (τ : CompactType (compactLeviCoordinateAlgebra
      ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card) (c ∘ e.symm ∘ Sum.inl)))
      (σ : CompactType (compactLeviCoordinateAlgebra (contentLocalComplementSet c a).card
        (c ∘ e.symm ∘ Sum.inr))) (θ : LeviCompactType B₀) (ξ : C.Weight)
      (α : Fin ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card) → ℂ)
      (η : Fin (contentLocalComplementSet c a).card → ℂ),
    (∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inl i)) = α i) →
    (∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inr i)) = η i) →
    ∀ (v : Fin τ.dim → ℂ) (w : Fin σ.dim → ℂ),
    OriginalSignedBlockHighestVector (p := (contentLevelIndexSet c a).card)
      (q := (contentLevelIndexSet c (-a)).card) (c ∘ e.symm ∘ Sum.inl) τ.action α v →
    OriginalNativeMatrixHighestVector (c ∘ e.symm ∘ Sum.inr) σ.action η w →
    ∀ F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ),
    Function.Injective F →
    (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact =
        θ.action.coact.comp F → C.IsLeviHighestWeight θ ξ := by
  intro e φ hφ τ σ θ ξ α η hα hη v w hv hw F hFinj hF
  apply originalContentCartan_product_highest n μ hμ hc C e φ.symm.toBialgHom
    ?_ ?_ ?_ ?_ ?_ τ σ θ ξ α η hα hη v w hv hw F hFinj hF
  · intro i j hij
    change (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inl i))) ≤
      (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inl j)))
    rw [contentLocalProductAxes_top, contentLocalProductAxes_top]
    exact (contentLevelIndex c a).monotone hij
  · intro i j hij
    change (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inr j))) ≤
      (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inr i)))
    rw [contentLocalProductAxes_bottom, contentLocalProductAxes_bottom]
    exact (contentLevelIndex c (-a)).monotone (Fin.rev_le_rev.mpr hij)
  · exact (contentLocalProductAxes_complement_mono c a ha).monotone
  · exact originalCompactProductLeftCoordinate_nativeTangent n c e φ hφ
  · exact originalCompactProductRightCoordinate_nativeTangent n c e φ hφ

end HighestTensor

end ClassicalFPP.SectionFour
