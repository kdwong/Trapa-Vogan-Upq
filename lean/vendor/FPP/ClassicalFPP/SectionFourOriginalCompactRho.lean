import ClassicalFPP.SectionFourOriginalCompactWeightData
import ClassicalFPP.SectionFourContents
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem positive_pair_coordinate_sum (n : ℕ) (k : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j then ((if i = k then 1 else 0) - (if j = k then 1 else 0) : ℂ) else 0) =
        (n : ℂ) - 1 - 2 * k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp [Fin.sum_univ_succ]
    · have hz : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp [Fin.sum_univ_succ, ih, hz]
      ring

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "h" => originalNativeCompactCartan n
local notation "W" => Module.Dual ℂ h
local notation "D" => originalNativeCompactWeightData n
local notation "ψ" => originalNativeCompactWeightCoordinates n

abbrev OriginalPositiveCompactRoot :=
  {α : (h).root // 0 < (α.1 (originalNativeCompactPositiveElement n)).re}

abbrev OriginalPositiveCompactPair :=
  {p : Fin n × Fin n // p.1 < p.2}

private def positiveCompactRootMap (α : OriginalPositiveCompactRoot n) :
    OriginalPositiveCompactPair n :=
  ⟨(originalNativeCompactRootPair n α.val).val,
    (originalNativeCompactPositiveElement_positive_iff n α.val).mp α.property⟩

private theorem positiveCompactRootMap_injective : Function.Injective (positiveCompactRootMap n) := by
  intro α β he
  have hp := congrArg (fun p : OriginalPositiveCompactPair n ↦ p.val) he
  apply Subtype.ext
  apply Subtype.ext
  apply Weight.ext
  intro H
  have hα := (originalNativeCompactRootPair n α.val).property.2 H
  have hβ := (originalNativeCompactRootPair n β.val).property.2 H
  have hi := congrArg Prod.fst hp
  have hj := congrArg Prod.snd hp
  exact hα.trans ((congrArg₂ (fun (i j : Fin n) ↦
    originalNativeCompactLieEquiv n H.val i i - originalNativeCompactLieEquiv n H.val j j)
      hi hj).trans hβ.symm)

private theorem positiveCompactRootMap_surjective : Function.Surjective (positiveCompactRootMap n) := by
  intro p
  obtain ⟨α, hα⟩ := exists_originalNativeCompact_root_of_pair n p.val.1 p.val.2 (ne_of_lt p.property)
  have he : (originalNativeCompactRootPair n α).val = p.val := by
    apply Prod.ext
    · exact (originalNativeCompact_root_pair_unique n
        (originalNativeCompactRootPair n α).property.1
          (fun H ↦ ((originalNativeCompactRootPair n α).property.2 H).symm.trans (hα H))).1
    · exact (originalNativeCompact_root_pair_unique n
        (originalNativeCompactRootPair n α).property.1
          (fun H ↦ ((originalNativeCompactRootPair n α).property.2 H).symm.trans (hα H))).2
  have hpos : 0 < (α.1 (originalNativeCompactPositiveElement n)).re := by
    apply (originalNativeCompactPositiveElement_positive_iff n α).mpr
    have hi := congrArg Prod.fst he
    have hj := congrArg Prod.snd he
    simpa only [hi, hj] using p.property
  exact ⟨⟨α, hpos⟩, Subtype.ext he⟩

/-- The actual positive compact roots are indexed once each by i<j. -/
def originalPositiveCompactRootEquiv :
    OriginalPositiveCompactRoot n ≃ OriginalPositiveCompactPair n :=
  Equiv.ofBijective (positiveCompactRootMap n)
    ⟨positiveCompactRootMap_injective n, positiveCompactRootMap_surjective n⟩

private theorem positive_compact_root_coordinate_sum (k : Fin n) :
    (∑ α ∈ Finset.univ.filter
      (fun α : (h).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re),
        (ψ α.1.toLinear) k) = (n : ℂ) - 1 - 2 * k.val := by
  classical
  let f (p : Fin n × Fin n) : ℂ :=
    (if p.1 = k then 1 else 0) - (if p.2 = k then 1 else 0)
  have hs :
      (∑ α ∈ Finset.univ.filter
        (fun α : (h).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re),
          (ψ α.1.toLinear) k) =
        ∑ α : OriginalPositiveCompactRoot n, (ψ α.val.1.toLinear) k :=
    Finset.sum_subtype _ (by simp) _
  have he : (∑ α : OriginalPositiveCompactRoot n, (ψ α.val.1.toLinear) k) =
      ∑ p : OriginalPositiveCompactPair n, f p.val := by
    apply Fintype.sum_equiv (originalPositiveCompactRootEquiv n)
    intro α
    change (ψ α.val.1.toLinear) k =
      (if (originalNativeCompactRootPair n α.val).val.1 = k then 1 else 0) -
        (if (originalNativeCompactRootPair n α.val).val.2 = k then 1 else 0)
    have hv := congrFun (originalNativeCompactWeightCoordinates_root n α.val) k
    simpa [Pi.single_apply, eq_comm] using hv
  have hp : (∑ p : OriginalPositiveCompactPair n, f p.val) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p :=
    (Finset.sum_subtype _ (by simp) f).symm
  have hn : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p) =
      (n : ℂ) - 1 - 2 * k.val := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact positive_pair_coordinate_sum n k
  exact hs.trans (he.trans (hp.trans hn))

/-- The half-sum of the positive compact roots in the actual original
compact weight datum has the standard diagonal coordinates. -/
theorem originalNativeCompact_rho_coordinates (k : Fin n) :
    (ψ (D).rho) k = ((n : ℂ) - 1 - 2 * k.val) / 2 := by
  classical
  let L : W →ₗ[ℂ] (Fin n → ℂ) := ψ
  change L ((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : (h).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re),
      α.1.toLinear) k = _
  rw [map_smul]
  change (1 / 2 : ℂ) * L (∑ α ∈ Finset.univ.filter
    (fun α : (h).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re),
      α.1.toLinear) k = _
  have hm : L (∑ α ∈ Finset.univ.filter
      (fun α : (h).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re),
        α.1.toLinear) k =
      ∑ α ∈ Finset.univ.filter
        (fun α : (h).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re),
          (L α.1.toLinear) k := by simp only [map_sum, Finset.sum_apply]
  rw [hm, positive_compact_root_coordinate_sum]
  ring

/-- The weight with prescribed coordinates on the original compact Cartan. -/
def originalNativeCompactWeight (v : Fin n → ℂ) : W :=
  (originalNativeCompactCartanBasis n).constr ℂ v

theorem originalNativeCompactWeight_coordinates (v : Fin n → ℂ) :
    ψ (originalNativeCompactWeight n v) = v := by
  ext i
  change (originalNativeCompactCartanBasis n).constr ℂ v (originalNativeCompactCartanBasis n i) = v i
  exact (originalNativeCompactCartanBasis n).constr_basis ℂ v i

/-- The original integral lowest weight plus twice the actual compact
rho has exactly the signed-site coordinates used in Lemma 4.1. -/
theorem originalNativeCompact_shifted_weight_coordinates (μ : Fin n → ℤ) :
    ψ (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) + 2 • (D).rho) =
      fun i ↦ (site μ i : ℂ) := by
  let ρ : W := (D).rho
  change ψ (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) +
    (2 : ℕ) • ρ) = _
  rw [map_add, map_nsmul]
  ext i
  change (ψ (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))) i +
    (2 : ℕ) • (ψ ρ) i = _
  change (ψ (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))) i +
    (2 : ℕ) • (ψ (D).rho) i = _
  rw [originalNativeCompactWeight_coordinates, originalNativeCompact_rho_coordinates]
  simp only [nsmul_eq_mul]
  dsimp only [site]
  push_cast
  ring

end ClassicalFPP.SectionFour
