import ClassicalFPP.SectionFourOriginalFullRoots
import ClassicalFPP.SectionFourOriginalCartanComparison
import ClassicalFPP.SectionFourFoldedWeight

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

def signedRealDiagonal {I : Type*} (v : I → ℝ) : I ⊕ I → ℝ :=
  Sum.elim v (fun i ↦ -v i)

private theorem integer_perturbed_ne_zero (m : ℤ) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (m : ℝ) + t ≠ 0 := by
  intro he
  have hm : (m : ℝ) < 0 := by linarith
  have hm' : (-1 : ℝ) < m := by linarith
  have hi : m < 0 := by exact_mod_cast hm
  have hi' : (-1 : ℤ) < m := by exact_mod_cast hm'
  omega

private theorem integer_nonnegative_of_perturbed_positive (m : ℤ) (t : ℝ)
    (ht : t < 1) (hpos : 0 < (m : ℝ) + t) : 0 ≤ m := by
  by_contra hm
  have hi : m ≤ -1 := by omega
  have hir : (m : ℝ) ≤ -1 := by exact_mod_cast hi
  linarith

/-- A positive perturbation smaller than one half on every original axis. -/
def originalLowestPerturbation (n : ℕ) (i : Fin n) : ℝ :=
  ((n : ℝ) - i.val) / (2 * (n : ℝ) + 1)

theorem originalLowestPerturbation_bounds (n : ℕ) (i : Fin n) :
    0 < originalLowestPerturbation n i ∧ originalLowestPerturbation n i < 1 / 2 := by
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hnum : (0 : ℝ) < (n : ℝ) - i.val := by
    exact sub_pos.mpr (by exact_mod_cast i.isLt)
  constructor
  · exact div_pos hnum hden
  · apply (div_lt_iff₀ hden).mpr
    have hi : (0 : ℝ) ≤ i.val := by positivity
    linarith

private theorem perturbation_strictAnti (n : ℕ) : StrictAnti (originalLowestPerturbation n) := by
  intro i j hij
  change ((n : ℝ) - j.val) / (2 * (n : ℝ) + 1) <
    ((n : ℝ) - i.val) / (2 * (n : ℝ) + 1)
  apply (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)).mpr
  have hi : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith

/-- The full positive choice obtained from the actual shifted lowest weight. -/
def originalLowestPositiveVector {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) : ℝ :=
  (site μ i : ℝ) + originalLowestPerturbation n i

theorem originalLowestPositiveVector_strictAnti {n : ℕ} (μ : Fin n → ℤ)
    (hμ : Antitone μ) : StrictAnti (originalLowestPositiveVector μ) := by
  intro i j hij
  have hsite : site μ j < site μ i := by
    have hm := hμ (le_of_lt hij)
    have hv : i.val < j.val := hij
    dsimp only [site]
    omega
  have hs : (site μ j : ℝ) < site μ i := by exact_mod_cast hsite
  have ht := perturbation_strictAnti n hij
  change (site μ j : ℝ) + originalLowestPerturbation n j <
    (site μ i : ℝ) + originalLowestPerturbation n i
  linarith

private theorem positive_vector_sum_ne_zero {n : ℕ} (μ : Fin n → ℤ) (i j : Fin n) :
    originalLowestPositiveVector μ i + originalLowestPositiveVector μ j ≠ 0 := by
  have hi := originalLowestPerturbation_bounds n i
  have hj := originalLowestPerturbation_bounds n j
  have hne := integer_perturbed_ne_zero (site μ i + site μ j)
    (originalLowestPerturbation n i + originalLowestPerturbation n j)
    (by linarith) (by linarith)
  intro he
  apply hne
  simp only [Int.cast_add]
  change (site μ i : ℝ) + (site μ j : ℝ) +
    (originalLowestPerturbation n i + originalLowestPerturbation n j) = 0
  change (site μ i : ℝ) + originalLowestPerturbation n i +
    ((site μ j : ℝ) + originalLowestPerturbation n j) = 0 at he
  linarith

theorem originalLowestPositiveVector_signed_injective {n : ℕ} (μ : Fin n → ℤ)
    (hμ : Antitone μ) :
    Function.Injective (nativeSignedDiagonal (fun i ↦ (originalLowestPositiveVector μ i : ℂ))) := by
  have hs := originalLowestPositiveVector_strictAnti μ hμ
  intro p q he
  have hr := congrArg Complex.re he
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      congr 1
      apply hs.injective
      exact hr
    | inr j =>
      exfalso
      apply positive_vector_sum_ne_zero μ i j
      change originalLowestPositiveVector μ i = -originalLowestPositiveVector μ j at hr
      linarith
  | inr i =>
    cases q with
    | inl j =>
      exfalso
      apply positive_vector_sum_ne_zero μ i j
      change -originalLowestPositiveVector μ i = originalLowestPositiveVector μ j at hr
      linarith
    | inr j =>
      congr 1
      apply hs.injective
      change -originalLowestPositiveVector μ i = -originalLowestPositiveVector μ j at hr
      exact neg_injective hr

private def signedIntegerSites {n : ℕ} (μ : Fin n → ℤ) : Fin n ⊕ Fin n → ℤ :=
  Sum.elim (site μ) (fun i ↦ -site μ i)

private theorem signed_positive_vector {n : ℕ} (μ : Fin n → ℤ) (p : Fin n ⊕ Fin n) :
    signedRealDiagonal (originalLowestPositiveVector μ) p =
      (signedIntegerSites μ p : ℝ) + signedRealDiagonal (originalLowestPerturbation n) p := by
  cases p <;> simp [signedRealDiagonal, originalLowestPositiveVector, signedIntegerSites] <;> ring

private theorem signed_perturbation_bounds (n : ℕ) (p : Fin n ⊕ Fin n) :
    -(1 / 2 : ℝ) < signedRealDiagonal (originalLowestPerturbation n) p ∧
      signedRealDiagonal (originalLowestPerturbation n) p < 1 / 2 := by
  cases p with
  | inl i =>
    have hi := originalLowestPerturbation_bounds n i
    change -(1 / 2 : ℝ) < originalLowestPerturbation n i ∧
      originalLowestPerturbation n i < 1 / 2
    constructor <;> linarith
  | inr i =>
    have hi := originalLowestPerturbation_bounds n i
    change -(1 / 2 : ℝ) < -originalLowestPerturbation n i ∧
      -originalLowestPerturbation n i < 1 / 2
    constructor <;> linarith

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "𝔱" => originalNativeFullCartan n
local notation "𝔱c" => originalNativeCompactCartan n

theorem originalNativeFull_root_real_coordinates (α : (𝔱).root) :
    ∃ p q : Fin n ⊕ Fin n, p ≠ q ∧ ∀ c : Fin n → ℝ,
      (α.1 (originalNativeFullCartanParameter n c)).re =
        signedRealDiagonal c p - signedRealDiagonal c q := by
  obtain ⟨p, q, hpq, he⟩ := originalNativeFull_root_coordinates n α
  refine ⟨p, q, hpq, ?_⟩
  intro c
  rw [he, originalNativeFullCartanCoordinates_parameter]
  cases p <;> cases q <;> simp [nativeSignedDiagonal, signedRealDiagonal]

def originalLowestPositiveCartan (μ : Fin n → ℤ) (hμ : Antitone μ) : PositiveCartan g :=
  originalNativeFullPositiveCartan n (originalLowestPositiveVector μ)
    (originalLowestPositiveVector_signed_injective μ hμ)

/-- Every positive full root is nonnegative on the original shifted site vector. -/
theorem originalLowestPositiveCartan_site_nonnegative (μ : Fin n → ℤ) (hμ : Antitone μ)
    (α : (𝔱).root)
    (hα : (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α) :
    0 ≤ (α.1 (originalNativeFullCartanParameter n (fun i ↦ (site μ i : ℝ)))).re := by
  have hpos := ((originalLowestPositiveCartan n μ hμ).rootBase_isPos_iff α).mp hα
  change 0 < (α.1 (originalNativeFullCartanParameter n (originalLowestPositiveVector μ))).re at hpos
  obtain ⟨p, q, _, he⟩ := originalNativeFull_root_real_coordinates n α
  have hb :
      (α.1 (originalNativeFullCartanParameter n (originalLowestPositiveVector μ))).re =
        ((signedIntegerSites μ p - signedIntegerSites μ q : ℤ) : ℝ) +
          (signedRealDiagonal (originalLowestPerturbation n) p -
            signedRealDiagonal (originalLowestPerturbation n) q) := by
    rw [he, signed_positive_vector, signed_positive_vector, Int.cast_sub]
    ring
  have hy :
      (α.1 (originalNativeFullCartanParameter n (fun i ↦ (site μ i : ℝ)))).re =
        ((signedIntegerSites μ p - signedIntegerSites μ q : ℤ) : ℝ) := by
    rw [he]
    cases p <;> cases q <;> simp [signedRealDiagonal, signedIntegerSites]
  have hp := signed_perturbation_bounds n p
  have hq := signed_perturbation_bounds n q
  have hm := integer_nonnegative_of_perturbed_positive
    (signedIntegerSites μ p - signedIntegerSites μ q)
    (signedRealDiagonal (originalLowestPerturbation n) p -
      signedRealDiagonal (originalLowestPerturbation n) q)
    (by linarith) (by rw [← hb]; exact hpos)
  rw [hy]
  exact_mod_cast hm

/-- The positive system chosen from the original lowest weight extends
the original compact positive system. -/
theorem originalLowestPositiveCartan_compact_positivity (μ : Fin n → ℤ) (hμ : Antitone μ)
    (α : (𝔱c).root) :
    (0 < (α.1 (originalNativeCompactCartanParameter n (originalLowestPositiveVector μ))).re) ↔
      0 < (α.1 (originalNativeCompactPositiveElement n)).re := by
  let i := (originalNativeCompactRootPair n α).val.1
  let j := (originalNativeCompactRootPair n α).val.2
  have he :
      (α.1 (originalNativeCompactCartanParameter n (originalLowestPositiveVector μ))).re =
        originalLowestPositiveVector μ i - originalLowestPositiveVector μ j := by
    rw [(originalNativeCompactRootPair n α).property.2, originalNativeCompactLieEquiv_parameter]
    simp [i, j]
  rw [he, originalNativeCompactPositiveElement_positive_iff, sub_pos]
  have hs := originalLowestPositiveVector_strictAnti μ hμ
  constructor
  · intro hv
    by_contra hij
    have hji : j ≤ i := le_of_not_gt hij
    exact (not_lt_of_ge (hs.antitone hji)) hv
  · intro hij
    exact hs hij

theorem originalLowestPositiveCartan_exists (μ : Fin n → ℤ) (hμ : Antitone μ) :
    ∃ data : PositiveCartan g, data.h = originalNativeFullCartan n ∧
      (data.positiveElement : g) =
        originalNativeParameterElement n (originalLowestPositiveVector μ) :=
  ⟨originalLowestPositiveCartan n μ hμ, rfl, rfl⟩

end ClassicalFPP.SectionFour
