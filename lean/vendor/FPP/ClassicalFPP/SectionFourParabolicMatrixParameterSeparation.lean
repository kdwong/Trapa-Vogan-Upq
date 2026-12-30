import ClassicalFPP.SectionFourParabolicMatrixWeylCoroots

/-! Derived Harish--Chandra characters and the full scalar center separate matrix parameter rows. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan

private theorem rows_eq_of_differences_and_sum {n : ℕ} (lam η : Fin n → ℂ)
    (hd : ∀ i j, lam i - lam j = η i - η j) (hs : ∑ i, lam i = ∑ i, η i) : lam = η := by
  funext i
  have he := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ ↦ hd i j)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at he
  rw [hs] at he
  have hn : (n : ℂ) ≠ 0 := by
    have hn : n ≠ 0 := by have := i.isLt; omega
    exact_mod_cast hn
  have he' := congrArg (fun z : ℂ ↦ z + ∑ j, η j) he
  exact mul_left_cancel₀ hn (by simpa only [sub_add_cancel] using he')

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {S : Type*} [LieRing S] [LieAlgebra ℂ S] (n : ℕ)
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "I" => productMatrixCartanInclusion Q n e r hr

/-- The parameter coordinates on the actual defining matrix Cartan section. -/
def productMatrixParameterRow (lam : Module.Dual ℂ Q.C.h) : Fin n → ℂ :=
  fun i ↦ lam ((I) (matrixDiagonalUnit n i))

private theorem coroot_difference (lam : Module.Dual ℂ Q.C.h) (i j : Fin n) (hij : i ≠ j) :
    lam (Q.leviDerivedCartanInclusion (productMatrixDerivedCoroot Q n e r hr i j hij)) =
      productMatrixParameterRow Q n e r hr lam i - productMatrixParameterRow Q n e r hr lam j := by
  have hc : matrixCoroot n i j = matrixDiagonalUnit n i - matrixDiagonalUnit n j := by
    apply Subtype.ext
    change (matrixCoroot n i j).val = (matrixDiagonalUnit n i).val - (matrixDiagonalUnit n j).val
    rw [matrixCoroot_coe, matrixDiagonalUnit_coe, matrixDiagonalUnit_coe]
  rw [productMatrixDerivedCoroot_inclusion, hc, map_sub, map_sub]
  rfl

private theorem scalar_trace (lam : Module.Dual ℂ Q.C.h) :
    lam (Q.leviCenterCartanInclusion (productMatrixScalarCenter Q n e r hr)) =
      ∑ i, productMatrixParameterRow Q n e r hr lam i := by
  have hid : matrixDiagonalParameter n (fun _ ↦ 1) = ∑ i, matrixDiagonalUnit n i := by
    have he := matrixDiagonalUnit_span n (matrixDiagonalParameter n (fun _ ↦ 1))
    simpa only [matrixDiagonalParameter, Matrix.diagonal_apply_eq, one_smul] using he
  rw [productMatrixScalarCenter_inclusion, hid, map_sum, map_sum]
  rfl

/-- Equality of the actual derived Harish--Chandra characters together with
the full general linear central parameter determines the defining parameter row
up to an unsigned permutation. -/
theorem productMatrixParameterRow_permutation_of_derivedCharacter_and_center
    (lam η : Module.Dual ℂ Q.C.h)
    (hχ : Q.leviDerivedPositiveCartan.centralCharacter
        (lam.comp Q.leviDerivedCartanInclusion.toLinearMap) =
      Q.leviDerivedPositiveCartan.centralCharacter
        (η.comp Q.leviDerivedCartanInclusion.toLinearMap))
    (hZ : lam (Q.leviCenterCartanInclusion (productMatrixScalarCenter Q n e r hr)) =
      η (Q.leviCenterCartanInclusion (productMatrixScalarCenter Q n e r hr))) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      productMatrixParameterRow Q n e r hr lam (σ i) = productMatrixParameterRow Q n e r hr η i := by
  obtain ⟨w, hw⟩ := (Q.leviDerivedPositiveCartan.centralCharacter_eq_iff _ _).mp hχ
  obtain ⟨σ, hσ⟩ := productMatrixDerivedWeyl_coroot_evaluation Q n e r hr w
    (η.comp Q.leviDerivedCartanInclusion.toLinearMap)
  have hd (i j : Fin n) :
      productMatrixParameterRow Q n e r hr lam (σ i) - productMatrixParameterRow Q n e r hr lam (σ j) =
        productMatrixParameterRow Q n e r hr η i - productMatrixParameterRow Q n e r hr η j := by
    by_cases hij : i = j
    · subst j
      simp
    · have he := (LinearMap.congr_fun hw
        (productMatrixDerivedCoroot Q n e r hr (σ i) (σ j) (fun he ↦ hij (σ.injective he)))).trans
          (hσ i j hij)
      change lam (Q.leviDerivedCartanInclusion (productMatrixDerivedCoroot Q n e r hr
        (σ i) (σ j) (fun he ↦ hij (σ.injective he)))) =
          η (Q.leviDerivedCartanInclusion (productMatrixDerivedCoroot Q n e r hr i j hij)) at he
      rwa [coroot_difference, coroot_difference] at he
  have hs : (∑ i, productMatrixParameterRow Q n e r hr lam (σ i)) =
      ∑ i, productMatrixParameterRow Q n e r hr η i := by
    rw [Equiv.sum_comp]
    exact (scalar_trace Q n e r hr lam).symm.trans (hZ.trans (scalar_trace Q n e r hr η))
  refine ⟨σ, ?_⟩
  exact congrFun (rows_eq_of_differences_and_sum
    (fun i ↦ productMatrixParameterRow Q n e r hr lam (σ i))
    (productMatrixParameterRow Q n e r hr η) hd hs)

end ClassicalFPP.SectionFour
