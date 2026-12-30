import ClassicalFPP.SectionFourMatrixVermaHighest
import Mathlib.Order.Interval.Finset.Fin

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

/-- Equality of the shifted quadratic values separates dominant rows
whose difference is a sum of positive coordinate roots. -/
theorem matrix_norm_eq_of_dominant_root_sum
    (a b ρ : Fin n → ℝ) (ha : Antitone a) (hb : Antitone b) (hρ : StrictAnti ρ)
    (xs : List (MatrixLowerIndex n))
    (hroot : a - b = (xs.map fun p ↦
      (Pi.single p.val.2 1 : Fin n → ℝ) - Pi.single p.val.1 1).sum)
    (hnorm : (∑ i, (a i + ρ i) ^ 2) = ∑ i, (b i + ρ i) ^ 2) : a = b := by
  let F : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun δ ↦ ∑ i, δ i * (a i + b i + 2 * ρ i)
      map_add' := by intro δ ε; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c δ; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hzero : F (a - b) = 0 := by
    change (∑ i, (a i - b i) * (a i + b i + 2 * ρ i)) = 0
    have he : (∑ i, (a i - b i) * (a i + b i + 2 * ρ i)) =
        (∑ i, (a i + ρ i) ^ 2) - ∑ i, (b i + ρ i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he, hnorm, sub_self]
  have hpos (p : MatrixLowerIndex n) :
      0 < F ((Pi.single p.val.2 1 : Fin n → ℝ) - Pi.single p.val.1 1) := by
    change 0 < ∑ i, ((Pi.single p.val.2 1 : Fin n → ℝ) i -
      (Pi.single p.val.1 1 : Fin n → ℝ) i) * (a i + b i + 2 * ρ i)
    simp only [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h₁ := ha p.property.le
    have h₂ := hb p.property.le
    have h₃ := hρ p.property
    linarith
  have hempty : xs = [] := by
    by_contra hne
    have hs : 0 < (xs.map fun p ↦
        F ((Pi.single p.val.2 1 : Fin n → ℝ) - Pi.single p.val.1 1)).sum := by
      induction xs with
      | nil => exact False.elim (hne rfl)
      | cons p ys ih =>
        rw [List.map_cons, List.sum_cons]
        have hnonneg : 0 ≤ (ys.map fun q ↦
            F ((Pi.single q.val.2 1 : Fin n → ℝ) - Pi.single q.val.1 1)).sum := by
          apply List.sum_nonneg
          intro x hx
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
          exact (hpos q).le
        linarith [hpos p]
    have he := congrArg F hroot
    rw [hzero, map_list_sum, List.map_map] at he
    exact (ne_of_gt hs) he.symm
  simpa only [hempty, List.map_nil, List.sum_nil, sub_eq_zero] using hroot

/-- The $i$-th coefficient of the half sum of the positive coordinate roots. -/
def typeAPositiveRootHalfSum {J : Type*} [Fintype J] [LinearOrder J] (i : J) : ℝ :=
  ((∑ j with i < j, (1 : ℝ)) - (∑ j with j < i, (1 : ℝ))) / 2

/-- The half sum of the positive coordinate roots is strictly decreasing. -/
theorem matrix_halfSum_strictAnti :
    StrictAnti (fun i : Fin n ↦ typeAPositiveRootHalfSum i) := by
  have hvalue (i : Fin n) : typeAPositiveRootHalfSum i =
      ((n : ℝ) - 1) / 2 - i.val := by
    have hU : Finset.univ.filter (fun j : Fin n ↦ i < j) = Finset.Ioi i := by
      ext j
      simp
    have hL : Finset.univ.filter (fun j : Fin n ↦ j < i) = Finset.Iio i := by
      ext j
      simp
    simp only [typeAPositiveRootHalfSum, hU, hL, Finset.sum_const,
      Fin.card_Ioi, Fin.card_Iio, nsmul_eq_mul, mul_one]
    have hi : i.val ≤ n - 1 := by omega
    have hn : 1 ≤ n := by omega
    rw [Nat.cast_sub hi, Nat.cast_sub hn]
    ring
  intro i j hij
  change typeAPositiveRootHalfSum j < typeAPositiveRootHalfSum i
  rw [hvalue, hvalue]
  have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith

/-- The quadratic Casimir value is the shifted squared norm, up to
the constant squared norm of the half sum of the positive roots. -/
theorem matrixCasimirValue_real (a : Fin n → ℝ) :
    matrixCasimirValue (fun i ↦ (a i : ℂ)) =
      ((∑ i, ((a i + typeAPositiveRootHalfSum i) ^ 2 -
        typeAPositiveRootHalfSum i ^ 2) : ℝ) : ℂ) := by
  have hsum : (∑ i, ∑ j with i < j, (a i - a j)) =
      ∑ i, (2 * typeAPositiveRootHalfSum i) * a i := by
    have hswap : (∑ i, ∑ j with i < j, a j) =
        ∑ i, ∑ j with j < i, a i := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    simp_rw [Finset.sum_sub_distrib]
    rw [hswap, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h : 2 * typeAPositiveRootHalfSum i =
        (∑ j : Fin n with i < j, (1 : ℝ)) - ∑ j : Fin n with j < i, (1 : ℝ) := by
      unfold typeAPositiveRootHalfSum
      ring
    rw [h, sub_mul, Finset.sum_mul, Finset.sum_mul]
    simp only [one_mul]
  have hreal : (∑ i, a i ^ 2) + (∑ i, ∑ j with i < j, (a i - a j)) =
      ∑ i, ((a i + typeAPositiveRootHalfSum i) ^ 2 - typeAPositiveRootHalfSum i ^ 2) := by
    rw [hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold matrixCasimirValue
  simpa only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_sub] using congrArg Complex.ofReal hreal

/-- On dominant real rows, equality of the Casimir values excludes a
nonzero difference in the positive coordinate-root cone. -/
theorem matrixCasimirValue_eq_of_dominant_root_sum
    (a b : Fin n → ℝ) (ha : Antitone a) (hb : Antitone b)
    (xs : List (MatrixLowerIndex n))
    (hroot : a - b = (xs.map fun p ↦
      (Pi.single p.val.2 1 : Fin n → ℝ) - Pi.single p.val.1 1).sum)
    (hC : matrixCasimirValue (fun i ↦ (a i : ℂ)) =
      matrixCasimirValue (fun i ↦ (b i : ℂ))) : a = b := by
  rw [matrixCasimirValue_real, matrixCasimirValue_real] at hC
  have he : (∑ i, ((a i + typeAPositiveRootHalfSum i) ^ 2 - typeAPositiveRootHalfSum i ^ 2)) =
      ∑ i, ((b i + typeAPositiveRootHalfSum i) ^ 2 - typeAPositiveRootHalfSum i ^ 2) :=
    Complex.ofReal_injective hC
  simp only [Finset.sum_sub_distrib, sub_left_inj] at he
  exact matrix_norm_eq_of_dominant_root_sum a b _ ha hb matrix_halfSum_strictAnti xs hroot he

end ClassicalFPP.SectionFour
