import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # The double commutant of a finite-dimensional self-adjoint matrix algebra -/

noncomputable section
open Matrix Finset
open scoped ComplexOrder Matrix
namespace Upq.Invariant
variable {α : Type} [Fintype α] [DecidableEq α]

abbrev Mat (α : Type) := Matrix α α ℂ

private theorem project_inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (S : Submodule ℂ V) :
    ∃ P : V →ₗ[ℂ] V, (∀ A, P A ∈ S) ∧ (∀ A ∈ S, P A = A) ∧
      ∀ A, ∀ B ∈ S, inner ℂ B (A - P A) = 0 :=
  ⟨S.starProjection.toLinearMap, S.starProjection_apply_mem,
    fun _ h ↦ Submodule.starProjection_eq_self_iff.mpr h, fun A B h ↦
    (S.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal A) B h⟩

/-- Orthogonal projection for the trace pairing. -/
theorem projection (S : Submodule ℂ (Mat α)) :
    ∃ P : Mat α →ₗ[ℂ] Mat α, (∀ A, P A ∈ S) ∧ (∀ A ∈ S, P A = A) ∧
      ∀ A, ∀ B ∈ S, trace (Bᴴ * (A - P A)) = 0 := by
  let : NormedAddCommGroup (Mat α) := (1 : Mat α).toMatrixNormedAddCommGroup PosDef.one
  let : InnerProductSpace ℂ (Mat α) :=
    (1 : Mat α).toMatrixInnerProductSpace PosDef.one.posSemidef
  obtain ⟨P,hp,hq,hr⟩ := project_inner S
  refine ⟨P,hp,hq,fun A B h ↦ ?_⟩
  have he := hr A B h
  change trace ((A - P A) * 1 * Bᴴ) = 0 at he
  rw [mul_one, trace_mul_comm] at he
  exact he

omit [DecidableEq α] in
theorem trace_separates (S : Submodule ℂ (Mat α)) {A : Mat α}
    (ha : A ∈ S) (h : ∀ B ∈ S, trace (Bᴴ * A) = 0) : A = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff.mp (h A ha)

private def part (P : Mat α →ₗ[ℂ] Mat α) (i j : α) : Mat α :=
  Matrix.of fun a b ↦ P (single b j 1) a i

private theorem part_mul (P : Mat α →ₗ[ℂ] Mat α) (A : Mat α) (i j a b : α) :
    (part P i j * A) a b = P (A * single b j 1) a i := by
  have e : A * single b j 1 = ∑ k, A k b • single k j (1 : ℂ) := by
    ext l m
    by_cases hm : m = j
    · subst m
      simp [Matrix.sum_apply, single_apply]
    · simp [mul_single_apply_of_ne _ _ _ _ _ hm, Matrix.sum_apply,Ne.symm hm]
  rw [e,map_sum,Matrix.sum_apply,Matrix.mul_apply]
  simp only [part,of_apply,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]

/-- A self-adjoint unital subalgebra equals its double commutant.
The blocks of the projection with respect to the columns intertwine
left multiplication by every member of the algebra. -/
theorem bicommutant (S : Submodule ℂ (Mat α)) (one : 1 ∈ S)
    (mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (adj : ∀ A ∈ S, Aᴴ ∈ S)
    (C : Mat α) (h : ∀ T : Mat α, (∀ A ∈ S, A * T = T * A) → C * T = T * C) :
    C ∈ S := by
  obtain ⟨P,hm,hid,ho⟩ := projection S
  have eq (A : Mat α) (ha : A ∈ S) (X : Mat α) : A * P X = P (A * X) := by
    apply sub_eq_zero.mp
    apply trace_separates S (S.sub_mem (mul _ ha _ (hm X)) (hm _))
    intro B hb
    have he := ho X _ (mul _ (adj _ ha) _ hb)
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,mul_sub] at he
    rw [show A * P X - P (A * X) = A * X - P (A * X) - (A * X - A * P X) by abel,
      mul_sub,trace_sub,ho _ B hb,he,sub_zero]
  have inter (i j : α) := h (part P i j) (by
    intro A ha
    ext a b
    rw [part_mul,← eq _ ha]
    rfl)
  have hc (b j : α) : C * P (single b j 1) = P (C * single b j 1) := by
    ext a i
    rw [← part_mul,← inter]
    rfl
  have hd : (1 : Mat α) = ∑ j, single j j 1 := by
    ext a b
    simp [Matrix.sum_apply,single_apply,Matrix.one_apply,ite_and]
  have hf : C * P 1 = P (C * 1) := by
    rw [hd,map_sum,Finset.mul_sum,Finset.mul_sum,map_sum]
    exact sum_congr rfl fun j _ ↦ hc j j
  rw [hid _ one,mul_one] at hf
  rw [hf]
  exact hm C

end Upq.Invariant
