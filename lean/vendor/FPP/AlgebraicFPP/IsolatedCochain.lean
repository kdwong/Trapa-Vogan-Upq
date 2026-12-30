import AlgebraicFPP.RelativeCochainDetection

/-! An isolated nonzero coefficient produces a nonzero cohomology class. -/
noncomputable section
open LieAlgebra CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieCochain
open CategoryTheory.Limits

/-- If the two adjacent spaces vanish, every nonzero cochain in
degree $n$ determines a nonzero class. -/
theorem class_of_isolated_cochain
    {K : CochainComplex (ModuleCat.{0} ℂ) ℕ} (n : ℕ)
    (h : ∀ i, i ≠ n → ∀ y : K.X i, y = 0)
    (v : K.X n) (hv : v ≠ 0) :
    ∃ x : K.homology n, x ≠ 0 := by
  have hz (i : ℕ) (hi : i ≠ n) : IsZero (K.X i) := by
    letI : Subsingleton (K.X i) := ⟨fun u w ↦ (h i hi u).trans (h i hi w).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  have hd : K.d (n-1) n = 0 := by
    by_cases hn : n = 0
    · rw [hn]
      exact K.shape _ _ (by simp)
    exact (hz _ (by omega)).eq_of_src _ _
  have hi : (ComplexShape.up ℕ).prev n = n-1 := by
    cases n with
    | zero => exact CochainComplex.prev_nat_zero
    | succ i => exact CochainComplex.prev_nat_succ i
  letI := K.isIso_homologyπ (n-1) n hi hd
  letI := K.isIso_iCycles n (n+1) (by simp) ((hz _ (by omega)).eq_of_tgt _ _)
  obtain ⟨y,hy⟩ := ((ModuleCat.epi_iff_surjective (K.iCycles n)).mp inferInstance) v
  refine ⟨K.homologyπ n y,fun e ↦ hv ?_⟩
  have h₀ := ((ModuleCat.mono_iff_injective (K.homologyπ n)).mp inferInstance)
    (e.trans (map_zero _).symm)
  rw [← hy,h₀,map_zero]

end LieCochain

end ClassicalFPP
