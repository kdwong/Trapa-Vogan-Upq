import ClassicalFPP.ParabolicRhoDeformation
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

noncomputable section

open LieAlgebra RootPairing
open scoped BigOperators TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

universe a u

variable {A₀ B : Type a} {g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "Φ" => Q.C.h.root
local notation "R" => Q.C.rootSystem
local notation "Weight" => Module.Dual ℂ Q.C.h

private theorem root_at_coroot_im (β α : Φ) : ((R).root β ((R).coroot α)).im = 0 := by
  change (β.1 (IsKilling.coroot α.1)).im = 0
  rw [IsKilling.apply_coroot_eq_cast]
  simp

/-- The Weyl-invariant squared norm obtained by summing the squared absolute
values of the evaluations on all coroots. -/
def corootEvaluationNormSq (lam : Weight) : ℝ :=
  ∑ α : Φ, Complex.normSq (lam ((R).coroot α))

private theorem corootEvaluationNormSq_weyl (w : (R).weylGroup) (lam : Weight) :
    Q.corootEvaluationNormSq (w.1.weightEquiv R R lam) = Q.corootEvaluationNormSq lam := by
  symm
  apply Fintype.sum_equiv ((R).weylGroupToPerm w)
  intro α
  have hp := LinearMap.congr_fun
    (w.1.toHom.weight_coweight_transpose_apply R R ((R).coroot ((R).weylGroupToPerm w α))) lam
  change (w.1.weightEquiv R R lam) ((R).coroot ((R).weylGroupToPerm w α)) =
    lam (w.1.toHom.coweightMap ((R).coroot (w.1.indexEquiv α))) at hp
  rw [w.1.toHom.coroot_coweightMap_apply R R, Equiv.symm_apply_apply] at hp
  exact congrArg Complex.normSq hp.symm

private theorem corootEvaluationNormSq_pos {lam : Weight} (h : lam ≠ 0) :
    0 < Q.corootEvaluationNormSq lam := by
  have hn : ∃ α : Φ, lam ((R).coroot α) ≠ 0 := by
    by_contra! hz
    apply h
    apply LinearMap.ext
    intro v
    have he : Submodule.span ℂ (Set.range (R).coroot) ≤ LinearMap.ker lam := by
      rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      exact LinearMap.mem_ker.mpr (hz α)
    rw [RootPairing.IsRootSystem.span_coroot_eq_top] at he
    exact LinearMap.mem_ker.mp (he trivial)
  obtain ⟨α, hα⟩ := hn
  exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨α, Finset.mem_univ _, Complex.normSq_pos.mpr hα⟩

private theorem rootLength_re_pos (β : Φ) :
    0 < ((R).RootForm ((R).root β) ((R).root β)).re := by
  simp only [RootPairing.rootForm_apply_apply, Complex.re_sum]
  have hi (α : Φ) : ((R).coroot' α ((R).root β)).im = 0 := root_at_coroot_im Q β α
  simp only [Complex.mul_re, hi, mul_zero, sub_zero]
  refine Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨β, Finset.mem_univ _, ?_⟩
  have he : (R).coroot' β ((R).root β) = 2 := (R).root_coroot_two β
  rw [he]
  norm_num

private theorem rootCrossTerm_nonneg (lam : Weight) (β : Φ)
    (h : 0 ≤ (lam ((R).coroot β)).re) :
    0 ≤ ((R).RootForm lam ((R).root β)).re := by
  let d := (R).RootForm ((R).root β) ((R).root β)
  have hd : d.im = 0 := by
    simp only [d, RootPairing.rootForm_apply_apply, Complex.im_sum, Complex.mul_im,
      show ∀ α, ((R).coroot' α ((R).root β)).im = 0 from fun α ↦ root_at_coroot_im Q β α,
      mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hpol : lam ((R).Polarization ((R).root β)) = (R).RootForm ((R).root β) lam :=
    (R).toLinearMap_apply_apply_Polarization ((R).root β) lam
  have e := congrArg (fun x ↦ lam x) ((R).rootForm_self_smul_coroot β)
  change lam (d • (R).coroot β) = lam (2 • (R).Polarization ((R).root β)) at e
  simp only [map_smul, map_nsmul, smul_eq_mul, hpol] at e
  have h' := congrArg Complex.re e
  simp only [Complex.mul_re, hd, zero_mul, sub_zero, two_nsmul, Complex.add_re] at h'
  have hsym : (R).RootForm ((R).root β) lam = (R).RootForm lam ((R).root β) := by
    simp only [RootPairing.rootForm_apply_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsym] at h'
  have hp : 0 ≤ d.re * (lam ((R).coroot β)).re := mul_nonneg (rootLength_re_pos Q β).le h
  linarith only [h', hp]

private def rootSum (m : Φ → ℕ) : Weight :=
  ∑ β : Φ, (m β : ℂ) • (R).root β

private theorem rootSum_real (m : Φ → ℕ) (α : Φ) :
    (rootSum Q m ((R).coroot α)).im = 0 := by
  simp only [rootSum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Complex.im_sum,
    Complex.mul_im, root_at_coroot_im Q, Complex.natCast_im, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero]

private theorem rootSum_ne_zero (m : Φ → ℕ)
    (hroot : ∀ β : Φ, m β ≠ 0 → 0 < ((R).root β Q.grading).re)
    (hn : ∃ β, m β ≠ 0) : rootSum Q m ≠ 0 := by
  have hpos : 0 < (rootSum Q m Q.grading).re := by
    simp only [rootSum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ?_
    · by_cases hi : m i = 0
      · simp [hi]
      · exact mul_nonneg (Nat.cast_nonneg _) (hroot i hi).le
    · obtain ⟨β, hβ⟩ := hn
      exact ⟨β, Finset.mem_univ _, mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hβ)) (hroot β hβ)⟩
  intro e
  rw [e, LinearMap.zero_apply, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

private theorem corootEvaluationNormSq_add_rootSum (lam : Weight) (m : Φ → ℕ) :
    Q.corootEvaluationNormSq (lam + rootSum Q m) =
      Q.corootEvaluationNormSq lam + Q.corootEvaluationNormSq (rootSum Q m) +
        2 * ((R).RootForm lam (rootSum Q m)).re := by
  simp only [corootEvaluationNormSq, LinearMap.add_apply, Complex.normSq_add,
    Finset.sum_add_distrib, RootPairing.rootForm_apply_apply, Complex.re_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  have hr := rootSum_real Q m α
  have hc : conj (rootSum Q m ((R).coroot α)) = rootSum Q m ((R).coroot α) := by
    apply Complex.ext
    · simp
    · change -(rootSum Q m ((R).coroot α)).im = (rootSum Q m ((R).coroot α)).im
      rw [hr, neg_zero]
  rw [hc]
  rfl

/-- Adding a nonzero sum of nilradical roots with nonnegative integral
coefficients to a weakly good shifted weight cannot remain in its Weyl orbit. -/
theorem radicalRootSum_not_weylConjugate (lam : Weight) (m : Φ → ℕ)
    (hroot : ∀ β : Φ, m β ≠ 0 → 0 < ((R).root β Q.grading).re)
    (hlam : ∀ β : Φ, 0 < ((R).root β Q.grading).re → 0 ≤ (lam ((R).coroot β)).re)
    (hn : ∃ β, m β ≠ 0) (w : (R).weylGroup) :
    w.1.weightEquiv R R lam ≠ lam + ∑ β : Φ, (m β : ℂ) • (R).root β := by
  intro hw
  change w.1.weightEquiv R R lam = lam + rootSum Q m at hw
  have hcross : 0 ≤ ((R).RootForm lam (rootSum Q m)).re := by
    simp only [rootSum, map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    refine Finset.sum_nonneg fun β _ ↦ ?_
    by_cases hβ : m β = 0
    · simp [hβ]
    · exact mul_nonneg (Nat.cast_nonneg _) (rootCrossTerm_nonneg Q lam β (hlam β (hroot β hβ)))
  have hp := corootEvaluationNormSq_pos Q (rootSum_ne_zero Q m hroot hn)
  have he := corootEvaluationNormSq_weyl Q w lam
  rw [hw, corootEvaluationNormSq_add_rootSum] at he
  linarith only [he, hp, hcross]

/-- The Weyl-orbit exclusion holds everywhere on the nilradical half-sum ray
starting at a weakly good shifted parameter. -/
theorem radicalRootSum_not_weylConjugate_rhoRay (lam : Weight)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam)) (t : ℝ) (ht : 0 ≤ t)
    (m : Φ → ℕ)
    (hroot : ∀ β : Φ, m β ≠ 0 → 0 < ((R).root β Q.grading).re)
    (hn : ∃ β, m β ≠ 0) (w : (R).weylGroup) :
    let ν := (lam + (t : ℂ) • Q.rhoU) + Q.rhoU
    w.1.weightEquiv R R ν ≠ ν + ∑ β : Φ, (m β : ℂ) • (R).root β := by
  dsimp only
  refine Q.radicalRootSum_not_weylConjugate _ m hroot (fun β hβ ↦ ?_) hn w
  let α : Q.RadicalRoot := ⟨β, hβ⟩
  have hx := hgood α
  have hp := Q.rhoU_radical_coroot_pos α
  have he :
      ((lam + (t : ℂ) • Q.rhoU + Q.rhoU) ((R).coroot β)).re =
        Q.shiftedPairing lam α + t * (Q.rhoU ((R).coroot β)).re := by
    simp only [shiftedPairing, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [he]
  exact add_nonneg hx (mul_nonneg ht hp.le)

/-- A nonzero nilradical root sum changes the ambient infinitesimal
character everywhere on the weakly good deformation ray. -/
theorem centralCharacter_add_radicalRootSum_ne (lam : Weight)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam)) (t : ℝ) (ht : 0 ≤ t)
    (m : Φ → ℕ)
    (hroot : ∀ β : Φ, m β ≠ 0 → 0 < ((R).root β Q.grading).re)
    (hn : ∃ β, m β ≠ 0) :
    let ν := (lam + (t : ℂ) • Q.rhoU) + Q.rhoU
    Q.C.centralCharacter (ν + ∑ β : Φ, (m β : ℂ) • (R).root β) ≠ Q.C.centralCharacter ν := by
  dsimp only
  intro he
  obtain ⟨w, hw⟩ := (Q.C.centralCharacter_eq_iff _ _).mp he
  exact Q.radicalRootSum_not_weylConjugate_rhoRay lam hgood t ht m hroot hn w hw.symm

end ClassicalFPP.ProperThetaStableParabolic
