import ClassicalFPP.SectionThreeClassicalCoroots
import ClassicalFPP.SectionThreeRange

noncomputable section

open Module
open scoped Classical TensorProduct

namespace ClassicalFPP.SectionThree

/-- The union of the coordinate root shapes occurring in types B, C and D.
Each individual root system uses only its own root shapes. -/
def IsClassicalCoordinateRoot {κ V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : κ → V) (v : V) : Prop :=
  (∃ i j, i ≠ j ∧ v = e i - e j) ∨
  (∃ i j, i ≠ j ∧ (v = e i + e j ∨ v = -(e i + e j))) ∨
  (∃ i, v = e i ∨ v = -e i ∨ v = (2 : ℂ) • e i ∨ v = -((2 : ℂ) • e i))

section Coordinates

variable {ι κ V N : Type*} [Fintype ι] [Fintype κ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ V N) [P.IsRootSystem] (B : P.InvariantForm)
  (e : Basis κ ℂ V) (c : ℂ) (hc : c ≠ 0)
  (he : ∀ i j, B.form (e i) (e j) = if i = j then c else 0)

include hc he

/-- For the grading which is one on a unitary segment and zero on its
complement, every radical coroot has one of the stated off-Levi expressions.
The assertion is deduced from the root vectors and reflection invariance. -/
theorem classical_radical_coroot_expression
    (I : Set κ) (grade : V →ₗ[ℂ] ℂ)
    (hgrade : ∀ i, grade (e i) = if i ∈ I then 1 else 0)
    (β : ι) (hroot : IsClassicalCoordinateRoot e (P.root β))
    (hpositive : 0 < (grade (P.root β)).re) (x : V) :
    ∃ d : OffLeviExpression I,
      (P.coroot' β x).re = d.eval (fun i ↦ (e.repr x i).re) := by
  rcases hroot with ⟨i, j, hij, hr⟩ | ⟨i, j, hij, hr | hr⟩ |
    ⟨i, hr | hr | hr | hr⟩
  · have hi : i ∈ I := by
      by_contra hi
      by_cases hj : j ∈ I <;>
        norm_num [hr, map_sub, hgrade, hi, hj] at hpositive
    have hj : j ∉ I := by
      intro hj
      norm_num [hr, map_sub, hgrade, hi, hj] at hpositive
    refine ⟨.difference i j hi hj, ?_⟩
    simpa [OffLeviExpression.eval] using congrArg Complex.re
      (coroot_pairing_of_difference P B e c hc he β i j hij hr x)
  · have hpair := congrArg Complex.re
      (coroot_pairing_of_sum P B e c hc he β i j hij hr x)
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ I
      · exact ⟨.sumInternal i j hi hj hij, by simpa [OffLeviExpression.eval] using hpair⟩
      · exact ⟨.sumMixed i j hi hj, by simpa [OffLeviExpression.eval] using hpair⟩
    · have hj : j ∈ I := by
        by_contra hj
        norm_num [hr, map_add, hgrade, hi, hj] at hpositive
      exact ⟨.sumMixed j i hj hi, by simpa [OffLeviExpression.eval, add_comm] using hpair⟩
  · exfalso
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      norm_num [hr, map_neg, map_add, hgrade, hi, hj] at hpositive
  · have hi : i ∈ I := by
      by_contra hi
      norm_num [hr, hgrade, hi] at hpositive
    refine ⟨.shortB i hi, ?_⟩
    simpa [OffLeviExpression.eval] using congrArg Complex.re
      (coroot_pairing_of_axis P B e c hc he β i hr x)
  · exfalso
    by_cases hi : i ∈ I <;> norm_num [hr, map_neg, hgrade, hi] at hpositive
  · have hi : i ∈ I := by
      by_contra hi
      norm_num [hr, map_smul, hgrade, hi] at hpositive
    refine ⟨.longC i hi, ?_⟩
    simpa [OffLeviExpression.eval] using congrArg Complex.re
      (coroot_pairing_of_double_axis P B e c hc he β i hr x)
  · exfalso
    by_cases hi : i ∈ I <;> norm_num [hr, map_neg, map_smul, hgrade, hi] at hpositive

/-- Strict good-range inequalities in the classical coordinate root systems. -/
theorem separated_classical_radical_pairings_positive
    (I : Set κ) (grade : V →ₗ[ℂ] ℂ)
    (hgrade : ∀ i, grade (e i) = if i ∈ I then 1 else 0)
    (hroot : ∀ β, IsClassicalCoordinateRoot e (P.root β))
    (x : V) {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ I, h ≤ (e.repr x i).re)
    (hlow : ∀ j ∉ I, |(e.repr x j).re| ≤ ℓ) :
    ∀ β, 0 < (grade (P.root β)).re → 0 < (P.coroot' β x).re := by
  intro β hβ
  obtain ⟨d, hd⟩ := classical_radical_coroot_expression P B e c hc he I grade hgrade
    β (hroot β) hβ x
  rw [hd]
  exact offLeviExpression_pos _ hh hlh hhigh hlow d

/-- For a full unitary Levi, positivity of every signed coordinate gives
strict positivity of every nilradical coroot pairing. -/
theorem full_unitary_classical_radical_pairings_positive
    (grade : V →ₗ[ℂ] ℂ) (hgrade : ∀ i, grade (e i) = 1)
    (hroot : ∀ β, IsClassicalCoordinateRoot e (P.root β))
    (x : V) (hpos : ∀ i, 0 < (e.repr x i).re) :
    ∀ β, 0 < (grade (P.root β)).re → 0 < (P.coroot' β x).re := by
  intro β hβ
  obtain ⟨d, hd⟩ := classical_radical_coroot_expression P B e c hc he Set.univ grade
    (fun i ↦ by simpa using hgrade i) β (hroot β) hβ x
  rw [hd]
  exact full_unitary_offLeviExpression_pos _ hpos d

end Coordinates

open LieAlgebra

universe a v w

variable {A₀ B : Type a} {g₀ : Type v} {κ : Type w} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [Fintype κ]

/-- Lemma 3.4 for the actual shifted parameter of a theta-stable parabolic
in standard classical coordinates. Coroot expressions are conclusions. -/
theorem separated_classical_parabolic_good_range
    (Q : ProperThetaStableParabolic P B) (param : Module.Dual ℂ Q.C.h)
    (form : Q.C.rootSystem.InvariantForm)
    (e : Basis κ ℂ (Module.Dual ℂ Q.C.h)) (c : ℂ) (hc : c ≠ 0)
    (he : ∀ i j, form.form (e i) (e j) = if i = j then c else 0)
    (I : Set κ) (hgrade : ∀ i, e i Q.grading = if i ∈ I then 1 else 0)
    (hroot : ∀ β, IsClassicalCoordinateRoot e (Q.C.rootSystem.root β))
    {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ I, h ≤ (e.repr (param + Q.rhoU) i).re)
    (hlow : ∀ j ∉ I, |(e.repr (param + Q.rhoU) j).re| ≤ ℓ) :
    ∀ β, 0 < Q.shiftedPairing param β := by
  intro β
  exact separated_classical_radical_pairings_positive Q.C.rootSystem form e c hc he I
    (Module.Dual.eval ℂ Q.C.h Q.grading) hgrade hroot (param + Q.rhoU)
    hh hlh hhigh hlow β.val β.property

/-- The full-unitary good-range assertion for the actual parabolic parameter. -/
theorem full_unitary_classical_parabolic_good_range
    (Q : ProperThetaStableParabolic P B) (param : Module.Dual ℂ Q.C.h)
    (form : Q.C.rootSystem.InvariantForm)
    (e : Basis κ ℂ (Module.Dual ℂ Q.C.h)) (c : ℂ) (hc : c ≠ 0)
    (he : ∀ i j, form.form (e i) (e j) = if i = j then c else 0)
    (hgrade : ∀ i, e i Q.grading = 1)
    (hroot : ∀ β, IsClassicalCoordinateRoot e (Q.C.rootSystem.root β))
    (hpositive : ∀ i, 0 < (e.repr (param + Q.rhoU) i).re) :
    ∀ β, 0 < Q.shiftedPairing param β := by
  intro β
  exact full_unitary_classical_radical_pairings_positive Q.C.rootSystem form e c hc he
    (Module.Dual.eval ℂ Q.C.h Q.grading) hgrade hroot (param + Q.rhoU)
    hpositive β.val β.property

end ClassicalFPP.SectionThree
