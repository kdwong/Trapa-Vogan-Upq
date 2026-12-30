import ClassicalFPP.SectionFourSymplecticInvariantForm
import ClassicalFPP.SectionThreeClassicalRange
import Mathlib.LinearAlgebra.Basis.SMul

/-! Signed weight bases preserve the symplectic coordinate root system. -/

noncomputable section
open Module
open scoped Classical

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

/-- Independent sign changes of a weight basis. -/
def signedSymplecticWeightBasis (e : Basis I ℂ V) (b : I → Bool) : Basis I ℂ V :=
  e.unitsSMul (fun i ↦ if b i then (-1 : ℂˣ) else 1)

theorem signedSymplecticWeightBasis_apply (e : Basis I ℂ V) (b : I → Bool) (i : I) :
    signedSymplecticWeightBasis e b i = if b i then -e i else e i := by
  cases hb : b i <;> simp [signedSymplecticWeightBasis, Basis.unitsSMul_apply, hb]

/-- The same sign changes permute the two signed copies of the axes. -/
def signedSymplecticAxisEquiv (b : I → Bool) : (I ⊕ I) ≃ (I ⊕ I) where
  toFun := Sum.elim (fun i ↦ if b i then Sum.inr i else Sum.inl i)
    (fun i ↦ if b i then Sum.inl i else Sum.inr i)
  invFun := Sum.elim (fun i ↦ if b i then Sum.inr i else Sum.inl i)
    (fun i ↦ if b i then Sum.inl i else Sum.inr i)
  left_inv p := by cases p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp_all
  right_inv p := by cases p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp_all

theorem signedCoordinateVector_signedWeightBasis (e : Basis I ℂ V) (b : I → Bool) (p : I ⊕ I) :
    signedCoordinateVector (signedSymplecticWeightBasis e b) p =
      signedCoordinateVector e (signedSymplecticAxisEquiv b p) := by
  cases p with
  | inl i => cases hb : b i <;> simp [signedCoordinateVector, signedSymplecticWeightBasis_apply,
      signedSymplecticAxisEquiv, hb]
  | inr i => cases hb : b i <;> simp [signedCoordinateVector, signedSymplecticWeightBasis_apply,
      signedSymplecticAxisEquiv, hb]

/-- Independent sign changes leave the actual type-C coordinate root set unchanged. -/
theorem symplecticCoordinateRoots_signedWeightBasis (e : Basis I ℂ V) (b : I → Bool) :
    symplecticCoordinateRoots (signedSymplecticWeightBasis e b) = symplecticCoordinateRoots e := by
  ext x
  constructor
  · rintro ⟨p, q, hpq, rfl⟩
    exact ⟨signedSymplecticAxisEquiv b p, signedSymplecticAxisEquiv b q,
      fun he ↦ hpq ((signedSymplecticAxisEquiv b).injective he), by
        rw [signedCoordinateVector_signedWeightBasis, signedCoordinateVector_signedWeightBasis]⟩
  · rintro ⟨p, q, hpq, rfl⟩
    refine ⟨(signedSymplecticAxisEquiv b).symm p, (signedSymplecticAxisEquiv b).symm q,
      fun he ↦ hpq ((signedSymplecticAxisEquiv b).symm.injective he), ?_⟩
    rw [signedCoordinateVector_signedWeightBasis, signedCoordinateVector_signedWeightBasis,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Every symplectic coordinate root has one of the classical root shapes
used in the proved good-range criterion. -/
theorem symplecticCoordinateRoot_isClassical (e : I → V) {x : V}
    (hx : x ∈ symplecticCoordinateRoots e) : SectionThree.IsClassicalCoordinateRoot e x := by
  obtain ⟨p, q, hpq, rfl⟩ := hx
  cases p with
  | inl i =>
    cases q with
    | inl j => exact Or.inl ⟨i, j, fun he ↦ hpq (congrArg Sum.inl he), rfl⟩
    | inr j =>
      by_cases hij : i = j
      · subst j
        exact Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl (by
          simp [signedCoordinateVector, two_smul])))⟩)
      · exact Or.inr (Or.inl ⟨i, j, hij, Or.inl (by simp [signedCoordinateVector])⟩)
  | inr i =>
    cases q with
    | inl j =>
      by_cases hij : i = j
      · subst j
        exact Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (by
          simp [signedCoordinateVector, two_smul]; abel)))⟩)
      · exact Or.inr (Or.inl ⟨i, j, hij, Or.inr (by simp [signedCoordinateVector]; abel)⟩)
    | inr j =>
      exact Or.inl ⟨j, i, fun he ↦ hpq (congrArg Sum.inr he.symm), by
        simp [signedCoordinateVector]; abel⟩

end ClassicalFPP.SectionFour
