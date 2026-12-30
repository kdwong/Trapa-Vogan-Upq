import SharedGK.Modules.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Evaluation of the trace Casimir in type A -/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private theorem sum_matrix_pairs {J A : Type*} [Fintype J] [LinearOrder J] [AddCommMonoid A]
    (f : J → J → A) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + ∑ i, ∑ j with i < j, (f i j + f j i) := by
  classical
  have hrow (i : J) : (∑ j, f i j) =
      f i i + (∑ j with i < j, f i j) + ∑ j with j < i, f i j := by
    calc
      _ = ∑ j, ((if j = i then f i j else 0) + (if i < j then f i j else 0) +
          (if j < i then f i j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases lt_trichotomy j i with h | rfl | h
        · simp [h, h.ne, h.not_gt]
        · simp
        · simp [h, h.ne', h.not_gt]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_filter]
  have hlo : (∑ i, ∑ j with j < i, f i j) = ∑ i, ∑ j with i < j, f j i := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  calc
    _ = (∑ i, f i i) + (∑ i, ∑ j with i < j, f i j) + ∑ i, ∑ j with j < i, f i j := by
      simp_rw [hrow, Finset.sum_add_distrib]
    _ = _ := by simp_rw [hlo, Finset.sum_add_distrib, add_assoc]

/-- The quadratic element of the real general linear Lie algebra for
the trace pairing.

-/
def typeAMatrixCasimir (J : Type*) [Fintype J] [DecidableEq J] :
    UniversalEnvelopingAlgebra ℝ (Matrix J J ℝ) :=
  ∑ i, ∑ j, UniversalEnvelopingAlgebra.ι ℝ (Matrix.single i j 1 : Matrix J J ℝ) *
    UniversalEnvelopingAlgebra.ι ℝ (Matrix.single j i 1 : Matrix J J ℝ)

/-- The trace Casimir evaluates by the diagonal character and the
sum of the positive roots at an upper triangular evaluation functional.

-/
theorem typeAMatrixCasimir_evaluation {J V : Type*} [Fintype J] [LinearOrder J]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (d : Matrix J J ℝ →ₗ⁅ℝ⁆ Module.End ℂ V) (F : V →ₗ[ℂ] ℂ) (a : J → ℂ)
    (hdiag : ∀ i v, F (d (Matrix.single i i 1) v) = a i * F v)
    (hup : ∀ i j, i < j → ∀ v, F (d (Matrix.single i j 1) v) = 0) (v : V) :
    F (UniversalEnvelopingAlgebra.lift ℝ d (typeAMatrixCasimir J) v) =
      ((∑ i, a i ^ 2) - ∑ i, ∑ j with i < j, (a i - a j)) * F v := by
  let E (i j : J) : Matrix J J ℝ := Matrix.single i j 1
  have hpair (i j : J) (hij : i < j) :
      F (d (E i j) (d (E j i) v)) + F (d (E j i) (d (E i j) v)) =
        -(a i - a j) * F v := by
    have hbracket : ⁅E i j, E j i⁆ = E i i - E j j := by
      simp only [E, Ring.lie_def, Matrix.single_mul_single_same, one_mul]
    have hl : d (E i i - E j j) = d (E i j) * d (E j i) - d (E j i) * d (E i j) := by
      rw [← hbracket, d.map_lie, Ring.lie_def]
    have heq := congrArg (fun u : Module.End ℂ V ↦ F (u v)) hl
    simp only [map_sub, LinearMap.sub_apply, Module.End.mul_apply, E, hdiag, hup i j hij,
      zero_sub] at heq
    rw [hup i j hij, zero_add, neg_mul, sub_mul, heq, neg_neg]
  calc
    _ = ∑ i, ∑ j, F (d (E i j) (d (E j i) v)) := by
      simp only [typeAMatrixCasimir, map_sum, map_mul, LinearMap.sum_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply, E]
    _ = (∑ i, a i ^ 2 * F v) + ∑ i, ∑ j with i < j, -(a i - a j) * F v := by
      rw [sum_matrix_pairs]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        simp only [E, hdiag, pow_two, mul_assoc]
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j hj
        exact hpair i j (Finset.mem_filter.mp hj).2
    _ = _ := by
      rw [sub_mul]
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, sub_eq_add_neg]

local notation "U[" J "]" => UniversalEnvelopingAlgebra ℝ (Matrix J J ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The quadratic element for the trace form commutes with the canonical
generators of the enveloping algebra.

-/
theorem typeAMatrixCasimir_mem_center (J : Type*) [Fintype J] [DecidableEq J] :
    typeAMatrixCasimir J ∈ Subalgebra.center ℝ
      (UniversalEnvelopingAlgebra ℝ (Matrix J J ℝ)) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
  intro X
  rw [← lie_skew, neg_eq_zero]
  let ι : Matrix J J ℝ →ₗ⁅ℝ⁆ U[J] := UniversalEnvelopingAlgebra.ι ℝ
  let E (i j : J) : Matrix J J ℝ := Matrix.single i j 1
  let e (i j : J) : U[J] := ι (E i j)
  have hbracket (i j : J) : ⁅X, E i j⁆ =
      (∑ k, X k i • E k j) - ∑ k, X j k • E i k := by
    ext a b
    change (X * E i j - E i j * X) a b =
      ((∑ k, X k i • E k j) - ∑ k, X j k • E i k) a b
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, E, Matrix.single_apply]
    by_cases h₁ : i = a <;> by_cases h₂ : j = b <;> simp [h₁, h₂, eq_comm]
  have hmap (Y Z : Matrix J J ℝ) : ι Y * ι Z - ι Z * ι Y = ι ⁅Y, Z⁆ :=
    (ι.map_lie Y Z).symm
  have hterm (i j : J) :
      ι X * (e i j * e j i) - (e i j * e j i) * ι X =
        ι ⁅X, E i j⁆ * e j i + e i j * ι ⁅X, E j i⁆ := by
    rw [← hmap, ← hmap]
    simp only [e, sub_mul, mul_sub, mul_assoc]
    abel
  have h14 : (∑ i, ∑ j, ∑ k, X k i • (e k j * e j i)) =
      ∑ i, ∑ j, ∑ k, X i k • (e i j * e j k) := by
    calc
      _ = ∑ i, ∑ k, ∑ j, X k i • (e k j * e j i) := by
        exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ = ∑ k, ∑ i, ∑ j, X k i • (e k j * e j i) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
  have h23 : (∑ i, ∑ j, ∑ k, X j k • (e i k * e j i)) =
      ∑ i, ∑ j, ∑ k, X k j • (e i j * e k i) :=
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
  change ι X * (∑ i, ∑ j, e i j * e j i) - (∑ i, ∑ j, e i j * e j i) * ι X = 0
  calc
    _ = ∑ i, ∑ j, (ι X * (e i j * e j i) - (e i j * e j i) * ι X) := by
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    _ = 0 := by
      simp only [hterm, hbracket, map_sub, map_sum, map_smul, sub_mul, mul_sub,
        Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h14, h23]
      abel

end Langlands.RealCoveringGroups
