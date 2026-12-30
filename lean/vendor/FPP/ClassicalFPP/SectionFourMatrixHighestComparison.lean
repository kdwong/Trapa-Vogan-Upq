import ClassicalFPP.SectionFourMatrixCasimirOrder

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Coordinate diagonal matrices in the general linear Cartan algebra. -/
def matrixDiagonalUnit (i : Fin n) : matrixDiagonalLie n :=
  matrixDiagonalParameter n (Pi.single i 1)

@[simp] theorem matrixDiagonalUnit_coe (i : Fin n) :
    (matrixDiagonalUnit n i : M) = Matrix.single i i 1 := by
  exact Matrix.diagonal_single i 1

@[simp] theorem matrixRowWeight_diagonalUnit (μ : Fin n → ℂ) (i : Fin n) :
    matrixRowWeight n μ (matrixDiagonalUnit n i) = μ i := by
  simp [matrixRowWeight, matrixUpperWeight, matrixDiagonalUnit,
    matrixDiagonalParameter, LinearMap.comp_apply, Matrix.diagonal_apply,
    Pi.single_apply]

theorem matrixDiagonalUnit_span (H : matrixDiagonalLie n) :
    H = ∑ i, H.val i i • matrixDiagonalUnit n i := by
  apply (matrixDiagonalCoordinates n).injective
  change (matrixDiagonalCoordinates n).toLinearMap H =
    (matrixDiagonalCoordinates n).toLinearMap (∑ i, H.val i i • matrixDiagonalUnit n i)
  simp only [map_sum, map_smul]
  ext j
  simp [matrixDiagonalUnit, matrixDiagonalCoordinates_parameter,
    Pi.single_apply]

/-- A weight is determined by its values on the coordinate diagonal matrices. -/
theorem matrix_weight_eq_row (ξ : Module.Dual ℂ (matrixDiagonalLie n)) :
    ξ = matrixRowWeight n (fun i ↦ ξ (matrixDiagonalUnit n i)) := by
  apply LinearMap.ext
  intro H
  conv_lhs => rw [matrixDiagonalUnit_span n H]
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ i, H.val i i * ξ (matrixDiagonalUnit n i)) =
    ∑ i, ξ (matrixDiagonalUnit n i) * H.val i i
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

/-- Finite-dimensionality makes every positive-root highest weight
nonnegative integral on the corresponding coordinate coroot. -/
theorem matrix_highest_coroot_nat {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule M V] [LieModule ℂ M V] [FiniteDimensional ℂ V]
    (ξ : Module.Dual ℂ (matrixDiagonalLie n)) (v : V) (hv : v ≠ 0)
    (hξ : ∀ H : matrixDiagonalLie n, ⁅(H : M), v⁆ = ξ H • v)
    (hpos : ∀ i j : Fin n, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (i j : Fin n) (hij : i < j) :
    ∃ m : ℕ, ξ (matrixDiagonalUnit n i) - ξ (matrixDiagonalUnit n j) = (m : ℂ) := by
  have ht := TauCeti.isSl2Triple_matrix_single (S := ℂ) i j hij.ne
  have hh : (Matrix.single i i (1 : ℂ) - Matrix.single j j 1 : M) =
      ((matrixDiagonalUnit n i - matrixDiagonalUnit n j : matrixDiagonalLie n) : M) := by
    change (Matrix.single i i (1 : ℂ) - Matrix.single j j 1 : M) =
      (matrixDiagonalUnit n i : M) - (matrixDiagonalUnit n j : M)
    rw [matrixDiagonalUnit_coe, matrixDiagonalUnit_coe]
  have hp : ht.HasPrimitiveVectorWith v
      (ξ (matrixDiagonalUnit n i) - ξ (matrixDiagonalUnit n j)) := by
    refine ⟨hv, ?_, hpos i j hij⟩
    rw [hh, hξ, map_sub]
  exact hp.exists_nat

/-- The real coordinate row of an ordinary highest weight is dominant. -/
theorem matrix_highest_realRow_antitone {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule M V] [LieModule ℂ M V] [FiniteDimensional ℂ V]
    (ξ : Module.Dual ℂ (matrixDiagonalLie n)) (v : V) (hv : v ≠ 0)
    (hξ : ∀ H : matrixDiagonalLie n, ⁅(H : M), v⁆ = ξ H • v)
    (hpos : ∀ i j : Fin n, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0) :
    Antitone (fun i ↦ (ξ (matrixDiagonalUnit n i)).re) := by
  intro i j hij
  rcases hij.eq_or_lt with h | h
  · exact h ▸ le_rfl
  · obtain ⟨m, hm⟩ := matrix_highest_coroot_nat n ξ v hv hξ hpos i j h
    have he := congrArg Complex.re hm
    simp only [Complex.sub_re, Complex.natCast_re] at he
    have hmpos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

/-- Real rows, viewed as weights of the complex diagonal algebra. -/
def matrixRealRowWeight : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℂ (matrixDiagonalLie n) where
  toFun a := matrixRowWeight n (fun i ↦ (a i : ℂ))
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro H
    change (∑ i, ((a i + b i : ℝ) : ℂ) * H.val i i) =
      (∑ i, (a i : ℂ) * H.val i i) + ∑ i, (b i : ℂ) * H.val i i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro H
    change (∑ i, ((c * a i : ℝ) : ℂ) * H.val i i) =
      (c : ℂ) * ∑ i, (a i : ℂ) * H.val i i
    simp [mul_assoc, Finset.mul_sum]

theorem matrixRealRowWeight_lower (p : MatrixLowerIndex n) :
    matrixRealRowWeight n ((Pi.single p.val.1 1 : Fin n → ℝ) - Pi.single p.val.2 1) =
      matrixLowerWeight n p := by
  apply LinearMap.ext
  intro H
  change (∑ i, (((Pi.single p.val.1 1 : Fin n → ℝ) i -
    (Pi.single p.val.2 1 : Fin n → ℝ) i : ℝ) : ℂ) * H.val i i) =
      H.val p.val.1 p.val.1 - H.val p.val.2 p.val.2
  have hs (k i : Fin n) : (((Pi.single k 1 : Fin n → ℝ) i : ℝ) : ℂ) =
      (Pi.single k (1 : ℂ) : Fin n → ℂ) i := by
    by_cases h : i = k <;> simp [Pi.single_apply, h]
  simp_rw [Complex.ofReal_sub, hs]
  simp [Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- A weight below a real highest row has a real coordinate row;
the difference of the rows is the corresponding positive-root sum. -/
theorem matrix_realRow_of_negative_root_word (a : Fin n → ℝ)
    (ξ : Module.Dual ℂ (matrixDiagonalLie n)) (xs : List (MatrixLowerIndex n))
    (hξ : ξ = matrixRowWeight n (fun i ↦ (a i : ℂ)) +
      (xs.map (matrixLowerWeight n)).sum) :
    ∃ b : Fin n → ℝ, ξ = matrixRowWeight n (fun i ↦ (b i : ℂ)) ∧
      a - b = (xs.map fun p ↦
        (Pi.single p.val.2 1 : Fin n → ℝ) - Pi.single p.val.1 1).sum := by
  let neg (p : MatrixLowerIndex n) : Fin n → ℝ :=
    Pi.single p.val.1 1 - Pi.single p.val.2 1
  let b := a + (xs.map neg).sum
  refine ⟨b, ?_, ?_⟩
  · change ξ = matrixRealRowWeight n b
    rw [show b = a + (xs.map neg).sum from rfl, map_add, map_list_sum, List.map_map]
    change ξ = matrixRealRowWeight n a + (xs.map (matrixLowerWeight n)).sum at hξ
    simpa only [Function.comp_def, neg, matrixRealRowWeight_lower] using hξ
  · have hs : ∀ ys : List (MatrixLowerIndex n),
        (ys.map fun p ↦ -neg p).sum = -(ys.map neg).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons p ys ih => simp only [List.map_cons, List.sum_cons, ih]; abel
    have he : (xs.map fun p ↦
        (Pi.single p.val.2 1 : Fin n → ℝ) - Pi.single p.val.1 1).sum =
        (xs.map fun p ↦ -neg p).sum := by
      congr 2
      funext p
      dsimp only [neg]
      abel
    rw [he, hs xs]
    dsimp only [b]
    abel

end ClassicalFPP.SectionFour
