import ClassicalFPP.SectionThreeClassicalCoroots
import ClassicalFPP.SectionThreeRange

noncomputable section

open Module LieAlgebra
open scoped BigOperators Classical TensorProduct

namespace ClassicalFPP.SectionThree

section Coordinates

variable {R ι κ V N : Type*} [Field R] [CharZero R] [Fintype ι] [Fintype κ]
  [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R V N) [P.IsRootSystem] (B : P.InvariantForm)
  (e : κ → V) (c d : R) (hc : c ≠ 0)
  (he : ∀ i j, B.form (e i) (e j) = (if i = j then c else 0) + d)

include hc he in
/-- In type A the coordinate vectors may satisfy a central linear relation.
Their common off-diagonal inner product cancels on every root difference. -/
theorem typeA_coroot_pairing_of_difference
    (β : ι) (i j : κ) (hij : i ≠ j) (hroot : P.root β = e i - e j)
    (lam : κ → R) (x : V) (hx : x = ∑ k, lam k • e k) :
    P.coroot' β x = lam i - lam j := by
  have hnorm : B.form (P.root β) (P.root β) = 2 * c := by
    simp [hroot, map_sub, LinearMap.sub_apply, he, hij, hij.symm] <;> ring
  have hvalue : B.form x (P.root β) = c * (lam i - lam j) := by
    rw [hroot, hx, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, map_sub, he, smul_eq_mul,
      add_sub_add_right_eq_sub, mul_sub, Finset.sum_sub_distrib]
    simp [mul_add, Finset.sum_add_distrib, mul_ite, mul_comm, mul_sub]
  have h := invariant_coroot_pairing P B β x
  rw [hnorm, hvalue] at h
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : R) ≠ 0) hc))
  exact h.trans (by ring)

end Coordinates

section ComplexCoordinates

variable {ι κ V N : Type*} [Fintype ι] [Fintype κ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ V N) [P.IsRootSystem] (B : P.InvariantForm)
  (e : κ → V) (c d : ℂ) (hc : c ≠ 0)
  (he : ∀ i j, B.form (e i) (e j) = (if i = j then c else 0) + d)

include hc he in
/-- Type A strict good range follows from the separation of the two
coordinate sets. No independent coordinate basis is required. -/
theorem separated_typeA_radical_pairings_positive
    (I : Set κ) (grade : V →ₗ[ℂ] ℂ)
    (hgrade : ∀ i, grade (e i) = if i ∈ I then 1 else 0)
    (hroot : ∀ β, ∃ i j, i ≠ j ∧ P.root β = e i - e j)
    (lam : κ → ℂ) (x : V) (hx : x = ∑ k, lam k • e k)
    {ℓ h : ℝ} (hlh : ℓ < h)
    (hhigh : ∀ i ∈ I, h ≤ (lam i).re) (hlow : ∀ j ∉ I, (lam j).re ≤ ℓ) :
    ∀ β, 0 < (grade (P.root β)).re → 0 < (P.coroot' β x).re := by
  intro β hβ
  obtain ⟨i, j, hij, hr⟩ := hroot β
  have hi : i ∈ I := by
    by_contra hi
    by_cases hj : j ∈ I <;> norm_num [hr, map_sub, hgrade, hi, hj] at hβ
  have hj : j ∉ I := by
    intro hj
    norm_num [hr, map_sub, hgrade, hi, hj] at hβ
  rw [typeA_coroot_pairing_of_difference P B e c d hc he β i j hij hr lam x hx,
    Complex.sub_re]
  exact sub_pos.mpr ((hlow j hj).trans_lt (hlh.trans_le (hhigh i hi)))

end ComplexCoordinates

universe a v w

variable {A₀ B : Type a} {g₀ : Type v} {κ : Type w} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [Fintype κ]

/-- Lemma 3.4 in type A, including the common central translation of the
coordinate vectors used to describe the grading. -/
theorem separated_typeA_parabolic_good_range
    (Q : ProperThetaStableParabolic P B) (param : Module.Dual ℂ Q.C.h)
    (form : Q.C.rootSystem.InvariantForm)
    (e : κ → Module.Dual ℂ Q.C.h) (c d t : ℂ) (hc : c ≠ 0)
    (he : ∀ i j, form.form (e i) (e j) = (if i = j then c else 0) + d)
    (I : Set κ) (hgrade : ∀ i, e i Q.grading = (if i ∈ I then 1 else 0) + t)
    (hroot : ∀ β, ∃ i j, i ≠ j ∧ Q.C.rootSystem.root β = e i - e j)
    (lam : κ → ℂ) (hparam : param + Q.rhoU = ∑ k, lam k • e k)
    {ℓ h : ℝ} (hlh : ℓ < h)
    (hhigh : ∀ i ∈ I, h ≤ (lam i).re) (hlow : ∀ j ∉ I, (lam j).re ≤ ℓ) :
    ∀ β, 0 < Q.shiftedPairing param β := by
  intro β
  obtain ⟨i, j, hij, hr⟩ := hroot β.val
  have hβ := β.property
  change 0 < (Q.C.rootSystem.root β.val Q.grading).re at hβ
  rw [hr, LinearMap.sub_apply] at hβ
  have hi : i ∈ I := by
    by_contra hi
    by_cases hj : j ∈ I <;> norm_num [hgrade, hi, hj, add_sub_add_right_eq_sub] at hβ
  have hj : j ∉ I := by
    intro hj
    norm_num [hgrade, hi, hj, add_sub_add_right_eq_sub] at hβ
  change (Q.C.rootSystem.coroot' β.val (param + Q.rhoU)).re > 0
  rw [typeA_coroot_pairing_of_difference Q.C.rootSystem form e c d hc he
    β.val i j hij hr lam _ hparam, Complex.sub_re]
  exact sub_pos.mpr ((hlow j hj).trans_lt (hlh.trans_le (hhigh i hi)))

end ClassicalFPP.SectionThree
