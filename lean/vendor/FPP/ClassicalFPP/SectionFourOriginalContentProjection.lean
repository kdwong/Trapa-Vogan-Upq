import ClassicalFPP.SectionFourOriginalDominantCone
import ClassicalFPP.SectionFourContents

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The content formula is the numerical chamber projection for every
ordering of the absolute sites, including repeated sites. -/
theorem originalContent_isChamberProjection {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (e : Equiv.Perm (Fin n))
    (he : Antitone (fun i ↦ (site μ (e i)).natAbs)) :
    IsChamberProjection (fun i ↦ (site μ (e i)).natAbs)
      (fun i ↦ splitSymplecticContent (absoluteSites μ) (site μ (e i)).natAbs) := by
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro x _ _
      simp
  | succ n =>
    have hsite (i : Fin (n + 1)) : site μ i = μ i + (n : ℤ) - 2 * i.val := by
      simp only [site, Nat.cast_add, Nat.cast_one]
      ring
    let b := fun i ↦ (site μ (e i)).natAbs
    let p := fun i ↦ splitSymplecticContent (absoluteSites μ) (b i)
    have hgap := splitSymplecticAbsoluteSites_two_step_spacing μ hμ e
      (by simpa only [hsite] using he)
    have hm : Finset.univ.val.map b = absoluteSites μ := by
      change Finset.univ.val.map ((fun i ↦ (site μ i).natAbs) ∘ e) = _
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
      rfl
    have hp : p = splitSymplecticSiteProjection b := by
      funext i
      rw [splitSymplecticSiteProjection_eq_content b he
        (by simpa only [b, hsite] using hgap), hm]
    have hs := splitSymplecticSiteProjection_spec b he
      (by simpa only [b, hsite] using hgap)
    change IsChamberProjection b p
    rw [hp]
    refine ⟨hs.1, hs.2.1, ?_⟩
    intro x hx hxpos
    have hd := hs.2.2 x hx hxpos
    have hn : 0 ≤ ∑ i, (x i - splitSymplecticSiteProjection b i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

theorem originalContent_zero (sites : Multiset ℕ) : splitSymplecticContent sites 0 = 0 := by
  apply max_eq_left
  simp only [Nat.cast_zero]
  change (0 : ℝ) - 1 - ((sites.filter (fun d ↦ d < 0)).card : ℝ) -
    ((sites.count 0 - 1 : ℕ) : ℝ) / 2 ≤ 0
  have hc := Nat.cast_nonneg (α := ℝ) (sites.filter (fun d ↦ d < 0)).card
  have ht := Nat.cast_nonneg (α := ℝ) (sites.count 0 - 1)
  linarith

theorem originalLowestSignedChange_signedContent {n : ℕ} (μ : Fin n → ℤ)
    (hμ : Antitone μ) (i : Fin n) :
    signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
      (originalLowestPositiveSigns n μ hμ) (signedContent μ) i =
      splitSymplecticContent (absoluteSites μ)
        (site μ (originalLowestAbsoluteOrder n μ hμ i)).natAbs := by
  rcases lt_trichotomy (site μ (originalLowestAbsoluteOrder n μ hμ i)) 0 with
      hn | hz | hp
  · have hb : ¬ 0 < originalLowestPositiveVector μ (originalLowestAbsoluteOrder n μ hμ i) := by
      intro h
      have hh := (originalLowestPositiveVector_positive_iff μ _).mp h
      omega
    simp [signedRealCoordinateChange, originalLowestPositiveSigns, originalRegularPositiveSigns,
      signedContent, Int.sign_eq_neg_one_of_neg hn, hb]
  · have hb := (originalLowestPositiveVector_positive_iff μ
      (originalLowestAbsoluteOrder n μ hμ i)).mpr (by omega)
    simp [signedRealCoordinateChange, originalLowestPositiveSigns, originalRegularPositiveSigns,
      signedContent, hz, originalContent_zero, hb]
  · have hb := (originalLowestPositiveVector_positive_iff μ
      (originalLowestAbsoluteOrder n μ hμ i)).mpr (le_of_lt hp)
    simp [signedRealCoordinateChange, originalLowestPositiveSigns, originalRegularPositiveSigns,
      signedContent, Int.sign_eq_one_of_pos hp, hb]

theorem originalLowestSignedContent_chamber {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    Antitone (signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
      (originalLowestPositiveSigns n μ hμ) (signedContent μ)) ∧
    ∀ i, 0 ≤ signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
      (originalLowestPositiveSigns n μ hμ) (signedContent μ) i := by
  have hp := originalContent_isChamberProjection μ hμ (originalLowestAbsoluteOrder n μ hμ)
    (originalLowestAbsoluteOrder_sites_antitone n μ hμ)
  have he : signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
      (originalLowestPositiveSigns n μ hμ) (signedContent μ) =
      fun i ↦ splitSymplecticContent (absoluteSites μ)
        (site μ (originalLowestAbsoluteOrder n μ hμ i)).natAbs :=
    funext (originalLowestSignedChange_signedContent μ hμ)
  rw [he]
  exact ⟨hp.1, hp.2.1⟩

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

/-- Euclidean projection onto dominance for the actual original full
roots; the grading determines the positive roots. -/
def OriginalFullProjection (b ν target : Fin n → ℝ) : Prop :=
  OriginalFullDominant n b target ∧
    ∀ v, OriginalFullDominant n b v →
      (∑ i : Fin n, (ν i - target i) ^ 2) ≤ ∑ i : Fin n, (ν i - v i) ^ 2

/-- The signed contents of Lemma 4.1 are the chamber projection for the
actual original full roots and the actual lowest-weight full half-sum. -/
theorem originalLowest_signedContent_projection (μ : Fin n → ℤ) (hμ : Antitone μ) :
    OriginalFullProjection n (originalLowestPositiveVector μ)
      (fun j ↦ (site μ j : ℝ) -
        originalRegularRhoCoordinates n (originalLowestPositiveVector μ)
          (originalLowestPositiveVector_signed_injective μ hμ) j) (signedContent μ) := by
  let σ := originalLowestAbsoluteOrder n μ hμ
  let ε := originalLowestPositiveSigns n μ hμ
  let ν := fun j ↦ (site μ j : ℝ) -
    originalRegularRhoCoordinates n (originalLowestPositiveVector μ)
      (originalLowestPositiveVector_signed_injective μ hμ) j
  let p := fun i ↦ splitSymplecticContent (absoluteSites μ) (site μ (σ i)).natAbs
  let t := fun i ↦ ((site μ (σ i)).natAbs : ℝ) - (n : ℝ) + i.val
  have hp := originalContent_isChamberProjection μ hμ σ
    (originalLowestAbsoluteOrder_sites_antitone n μ hμ)
  have hν : signedRealCoordinateChange σ ε ν = t :=
    funext (originalLowestSignedChange_shift_minus_rho n μ hμ)
  have hc : signedRealCoordinateChange σ ε (signedContent μ) = p :=
    funext (originalLowestSignedChange_signedContent μ hμ)
  refine ⟨(originalLowestFullDominant_iff n μ hμ _).mpr
    (originalLowestSignedContent_chamber μ hμ), ?_⟩
  intro v hv
  have hcone := (originalLowestFullDominant_iff n μ hμ v).mp hv
  have hd := hp.2.2 (signedRealCoordinateChange σ ε v) hcone.1 hcone.2
  change (∑ i, (ν i - signedContent μ i) ^ 2) ≤ ∑ i, (ν i - v i) ^ 2
  rw [← signedRealCoordinateChange_sq_dist σ ε ν (signedContent μ),
    ← signedRealCoordinateChange_sq_dist σ ε ν v, hν, hc]
  calc
    _ = ∑ i : Fin n, (p i - t i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i : Fin n, (signedRealCoordinateChange σ ε v i - t i) ^ 2 := hd
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

end ClassicalFPP.SectionFour
