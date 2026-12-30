import ClassicalFPP.SectionFourSymplecticInvariantForm
import ClassicalFPP.SectionFourOriginalWeightProjection

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate TensorProduct

set_option quotPrecheck false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

theorem normalizedSymplecticInvariantForm_compact {I H K N ι : Type*} [Fintype I] [DecidableEq I]
    [LieRing H] [LieAlgebra ℂ H] [LieRing K] [LieAlgebra ℂ K]
    [AddCommGroup N] [Module ℂ N] [Finite ι]
    (P : RootPairing ι ℂ (Module.Dual ℂ K) N) [P.IsRootSystem] (B : P.InvariantForm)
    (b : Basis I ℂ H) (e : H ≃ₗ⁅ℂ⁆ K)
    (he : Set.range P.root = symplecticCoordinateRoots (b.map e.toLinearEquiv).dualBasis)
    (i₀ : I) (μ ν : Module.Dual ℂ H) :
    (normalizedSymplecticInvariantForm P B (b.map e.toLinearEquiv).dualBasis he i₀).form
      (μ.comp e.symm.toLinearMap) (ν.comp e.symm.toLinearMap) =
        ∑ i, μ (b i) * ν (b i) := by
  have h := normalizedSymplecticInvariantForm_apply P B (b.map e.toLinearEquiv).dualBasis he i₀
    (μ.comp e.symm.toLinearMap) (ν.comp e.symm.toLinearMap)
  simpa only [Basis.dualBasis_repr, Basis.map_apply, LinearMap.comp_apply,
    LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, LieEquiv.coe_toLinearEquiv,
    LieEquiv.symm_apply_apply] using h

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "h" => originalNativeFullCartan n
local notation "hc" => originalNativeCompactCartan n
local notation "R" => IsKilling.rootSystem (h)
local notation "E" => originalNativeCartanEquiv n
local notation "ψ" => originalNativeCompactWeightCoordinates n

/-- The basis of the original full weight space dual to the original compact Cartan axes. -/
def originalNativeFullWeightBasis : Basis (Fin n) ℂ (Module.Dual ℂ (h)) :=
  ((originalNativeCompactCartanBasis n).map (E).toLinearEquiv).dualBasis

theorem originalNativeFullWeightBasis_eval (i : Fin n) (H : h) :
    originalNativeFullWeightBasis n i H = originalNativeFullCartanCoordinates n H i := by
  rw [originalNativeFullWeightBasis, Basis.dualBasis_apply, Basis.map_repr]
  change (originalNativeCompactCartanBasis n).repr ((E).symm H) i = _
  rw [originalNativeCompactCartanBasis_repr]
  have he := originalNativeCartanEquiv_coordinates n ((E).symm H)
  rw [(E).apply_symm_apply] at he
  exact congrFun he.symm i

private theorem full_root_signed_difference (p q : Fin n ⊕ Fin n) :
    originalFullRootFunctional n p q =
      signedCoordinateVector (originalNativeFullWeightBasis n) p -
        signedCoordinateVector (originalNativeFullWeightBasis n) q := by
  ext H
  cases p <;> cases q <;>
    simp [originalFullRootFunctional, signedCoordinateVector, originalNativeFullWeightBasis_eval,
      nativeSignedDiagonal]

/-- The actual full root system has precisely the symplectic signed coordinate roots. -/
theorem originalNativeFull_rootSystem_range :
    Set.range (R).root = symplecticCoordinateRoots (originalNativeFullWeightBasis n) := by
  ext ν
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨p, q, hpq, he⟩ := originalNativeFull_root_coordinates n α
    refine ⟨p, q, hpq, ?_⟩
    exact (LinearMap.ext he).trans (full_root_signed_difference n p q)
  · rintro ⟨p, q, hpq, rfl⟩
    obtain ⟨α, hα⟩ := exists_originalNativeFull_root_of_pair n p q hpq
    exact ⟨α, hα.trans (full_root_signed_difference n p q)⟩

/-- A normalized invariant form on the actual original full Cartan weight space. -/
def originalNativeFullInvariantForm (i₀ : Fin n) : (R).InvariantForm :=
  normalizedSymplecticInvariantForm (R) (R).toInvariantForm
    (originalNativeFullWeightBasis n) (originalNativeFull_rootSystem_range n) i₀

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem originalNativeFullInvariantForm_compact (i₀ : Fin n)
    (μ ν : Module.Dual ℂ (hc)) :
    (originalNativeFullInvariantForm n i₀).form
      (μ.comp (E).symm.toLinearMap) (ν.comp (E).symm.toLinearMap) =
        ∑ i, ψ μ i * ψ ν i := by
  exact normalizedSymplecticInvariantForm_compact (R) (R).toInvariantForm (originalNativeCompactCartanBasis n)
    (E) (originalNativeFull_rootSystem_range n) i₀ μ ν

/-- On real compact weights, the normalized full invariant form agrees with the
original compact weight form. -/
theorem originalNativeFullInvariantForm_agrees (i₀ : Fin n)
    (μ ν : Module.Dual ℂ (hc)) (hμ : OriginalCompactWeightIsReal n μ)
    (_hν : OriginalCompactWeightIsReal n ν) :
    originalNativeCompactWeightForm n μ ν =
      ((originalNativeFullInvariantForm n i₀).form
        (μ.comp (E).symm.toLinearMap) (ν.comp (E).symm.toLinearMap)).re := by
  apply (originalNativeCompactWeightForm_apply n μ ν).trans
  apply Eq.trans _ (congrArg Complex.re (originalNativeFullInvariantForm_compact n i₀ μ ν)).symm
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  have hi := originalCompactRealWeight_coordinates n μ hμ i
  have he : conj (ψ μ i) = ψ μ i := by
    apply Complex.ext <;> simp [hi]
  rw [he]

end ClassicalFPP.SectionFour
