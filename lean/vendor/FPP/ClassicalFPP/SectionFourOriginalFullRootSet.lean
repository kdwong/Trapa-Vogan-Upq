import ClassicalFPP.SectionFourOriginalFullRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootVectors

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem real_root_matrix_support {I : Type*} [Fintype I] [DecidableEq I] (p q s t : I ⊕ I)
    (he : symplecticMatrixRootVector p q s t ≠ 0) (v : I → ℝ) :
    Langlands.signedDiagonalCoordinate v s - Langlands.signedDiagonalCoordinate v t =
      Langlands.signedDiagonalCoordinate v p - Langlands.signedDiagonalCoordinate v q := by
  apply mul_right_cancel₀ he
  rw [← Langlands.diagonal_lie_apply, lie_symplecticMatrixRootVector]
  rfl

theorem complex_root_matrix_support {I : Type*} [Fintype I] [DecidableEq I] (p q s t : I ⊕ I)
    (he : symplecticMatrixRootVector p q s t ≠ 0) (v : I → ℂ) :
    nativeSignedDiagonal v s - nativeSignedDiagonal v t =
      nativeSignedDiagonal v p - nativeSignedDiagonal v q := by
  have hr := real_root_matrix_support p q s t he (fun i ↦ (v i).re)
  have hi := real_root_matrix_support p q s t he (fun i ↦ (v i).im)
  apply Complex.ext
  · cases p <;> cases q <;> cases s <;> cases t <;>
      simpa [nativeSignedDiagonal, Langlands.signedDiagonalCoordinate] using hr
  · cases p <;> cases q <;> cases s <;> cases t <;>
      simpa [nativeSignedDiagonal, Langlands.signedDiagonalCoordinate] using hi

theorem signed_coordinate_functions_injective {I : Type*} [Fintype I] [DecidableEq I] :
    Function.Injective (fun p : I ⊕ I ↦
      fun v : I → ℂ ↦ nativeSignedDiagonal v p) := by
  classical
  intro p q he
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      by_cases hij : i = j
      · exact congrArg Sum.inl hij
      · have h := congrFun he (Pi.single i 1)
        simp [nativeSignedDiagonal, Pi.single_apply, hij, Ne.symm hij] at h
    | inr j =>
      have h := congrFun he (Pi.single i 1)
      by_cases hij : i = j
      · subst j
        norm_num [nativeSignedDiagonal, Pi.single_apply] at h
      · simp [nativeSignedDiagonal, Pi.single_apply, hij, Ne.symm hij] at h
  | inr i =>
    cases q with
    | inl j =>
      have h := congrFun he (Pi.single i 1)
      by_cases hij : i = j
      · subst j
        norm_num [nativeSignedDiagonal, Pi.single_apply] at h
      · simp [nativeSignedDiagonal, Pi.single_apply, hij, Ne.symm hij] at h
    | inr j =>
      by_cases hij : i = j
      · exact congrArg Sum.inr hij
      · have h := congrFun he (Pi.single i 1)
        simp [nativeSignedDiagonal, Pi.single_apply, hij, Ne.symm hij] at h

variable (n : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "𝔱" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ 𝔱
local notation "Idx" => Fin n ⊕ Fin n
local notation "C" => originalNativeSymplecticMatrixCoordinates n
local notation "ζ" => originalNativeFullCartanCoordinates n

def originalFullRootFunctional (p q : Idx) : W where
  toFun H := nativeSignedDiagonal ((ζ) H) p - nativeSignedDiagonal ((ζ) H) q
  map_add' H T := by
    rw [map_add]
    cases p <;> cases q <;> simp [nativeSignedDiagonal] <;> ring
  map_smul' z H := by
    rw [map_smul]
    cases p <;> cases q <;> simp [nativeSignedDiagonal] <;> ring

theorem originalFullRootFunctional_ne_zero (p q : Idx) (hpq : p ≠ q) :
    originalFullRootFunctional n p q ≠ 0 := by
  intro he
  apply hpq
  apply signed_coordinate_functions_injective (I := Fin n)
  funext v
  have hz := LinearMap.congr_fun he ((ζ).symm v)
  change nativeSignedDiagonal ((ζ) ((ζ).symm v)) p -
    nativeSignedDiagonal ((ζ) ((ζ).symm v)) q = 0 at hz
  rw [(ζ).apply_symm_apply] at hz
  exact sub_eq_zero.mp hz

/-- Every nonzero signed coordinate difference occurs as an actual
root of the original full Cartan. -/
theorem exists_originalNativeFull_root_of_pair (p q : Idx) (hpq : p ≠ q) :
    ∃ α : (𝔱).root, α.1.toLinear = originalFullRootFunctional n p q := by
  classical
  let E : LieAlgebra.Symplectic.sp (Fin n) ℝ :=
    ⟨symplecticMatrixRootVector p q, symplecticMatrixRootVector_mem p q⟩
  let X : g := (C).lie.symm (symplecticRealInclusion E)
  let χ : 𝔱 → ℂ := originalFullRootFunctional n p q
  have hEX : ((C).lie X).val = (symplecticMatrixRootVector p q).map (algebraMap ℝ ℂ) := by
    change ((C).lie ((C).lie.symm _)).val = _
    rw [(C).lie.apply_symm_apply]
    rfl
  have hX : X ∈ genWeightSpace g χ := by
    apply (originalNativeFull_genWeightSpace_iff n χ X).mpr
    intro s t hst H
    have hr : symplecticMatrixRootVector p q s t ≠ 0 := by
      intro hz
      rw [hEX] at hst
      exact hst (by simp [hz])
    exact (complex_root_matrix_support p q s t hr ((ζ) H)).symm
  have hXne : X ≠ 0 := by
    intro hz
    have h := congrArg (fun Y : g ↦ ((C).lie Y).val p q) hz
    rw [hEX, map_zero] at h
    simpa [symplecticMatrixRootVector_apply] using h
  let w : Weight ℂ 𝔱 g :=
    ⟨χ, fun hz ↦ hXne (by simpa only [hz, LieSubmodule.mem_bot] using hX)⟩
  have hw : w.IsNonZero := by
    intro hz
    apply originalFullRootFunctional_ne_zero n p q hpq
    exact LinearMap.ext (fun H ↦ congrFun hz H)
  exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩, rfl⟩

/-- The finite set of distinct signed coordinate functionals. Repeated
matrix positions representing the same root contribute only once. -/
def originalFullRootSet : Finset W := by
  classical
  exact Finset.univ.offDiag.image (fun p : Idx × Idx ↦ originalFullRootFunctional n p.1 p.2)

theorem originalFullRootSet_mem_iff (χ : W) :
    χ ∈ originalFullRootSet n ↔ ∃ α : (𝔱).root, α.1.toLinear = χ := by
  classical
  constructor
  · intro hχ
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hχ
    exact exists_originalNativeFull_root_of_pair n p q (Finset.mem_offDiag.mp hpq).2.2
  · rintro ⟨α, rfl⟩
    obtain ⟨p, q, hpq, he⟩ := originalNativeFull_root_coordinates n α
    apply Finset.mem_image.mpr
    refine ⟨(p, q), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hpq⟩, ?_⟩
    exact LinearMap.ext (fun H ↦ (he H).symm)

private def actualFullRootMap (α : (𝔱).root) :
    {χ : W // χ ∈ originalFullRootSet n} :=
  ⟨α.1.toLinear, (originalFullRootSet_mem_iff n _).mpr ⟨α, rfl⟩⟩

private theorem actualFullRootMap_bijective : Function.Bijective (actualFullRootMap n) := by
  constructor
  · intro α β he
    have h := congrArg (fun χ : {χ : W // χ ∈ originalFullRootSet n} ↦ χ.val) he
    apply Subtype.ext
    apply Weight.ext
    intro H
    exact LinearMap.congr_fun h H
  · intro χ
    obtain ⟨α, hα⟩ := (originalFullRootSet_mem_iff n χ.val).mp χ.property
    exact ⟨α, Subtype.ext hα⟩

/-- An exact indexing of the actual full roots, without repeated signed
matrix positions. -/
def originalFullRootEquiv :
    (𝔱).root ≃ {χ : W // χ ∈ originalFullRootSet n} :=
  Equiv.ofBijective (actualFullRootMap n) (actualFullRootMap_bijective n)

theorem originalNativeFull_root_sum (H : 𝔱) :
    (∑ α ∈ Finset.univ.filter (fun α : (𝔱).root ↦ 0 < (α.1 H).re), α.1.toLinear) =
      ∑ χ ∈ (originalFullRootSet n).filter (fun χ ↦ 0 < (χ H).re), χ := by
  classical
  have he :
      (∑ α : (𝔱).root, if 0 < (α.1 H).re then α.1.toLinear else 0) =
      ∑ χ : {χ : W // χ ∈ originalFullRootSet n},
        if 0 < (χ.val H).re then χ.val else 0 := by
    apply Fintype.sum_equiv (originalFullRootEquiv n)
    intro α
    rfl
  rw [Finset.sum_filter]
  rw [Finset.sum_filter]
  have hs :
      (∑ χ ∈ originalFullRootSet n, if 0 < (χ H).re then χ else 0) =
      ∑ χ : {χ : W // χ ∈ originalFullRootSet n},
        if 0 < (χ.val H).re then χ.val else 0 :=
    Finset.sum_subtype (originalFullRootSet n) (fun _ ↦ Iff.rfl)
      (fun χ : W ↦ if 0 < (χ H).re then χ else 0)
  exact he.trans hs.symm

end ClassicalFPP.SectionFour
