import ClassicalFPP.SectionFourSymmetricTrace

noncomputable section
open Matrix
open scoped BigOperators

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → I → Prop) [DecidableRel p] (hp : ∀ i j, p i j ↔ p j i)

local notation "M" => Matrix I I ℂ

/-- Symmetric matrices supported on a specified symmetric set of positions. -/
def supportedSymmetricMatrices : Submodule ℂ M where
  carrier := {B | B.IsSymm ∧ ∀ i j, ¬ p i j → B i j = 0}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' := by
    rintro B C ⟨hB, hsB⟩ ⟨hC, hsC⟩
    exact ⟨hB.add hC, fun i j hij ↦ by simp [hsB i j hij, hsC i j hij]⟩
  smul_mem' := by
    rintro z B ⟨hB, hsB⟩
    exact ⟨hB.smul z, fun i j hij ↦ by simp [hsB i j hij]⟩

def supportedSymmetricProjection : Module.End ℂ M where
  toFun B i j := if p i j then (1 / 2 : ℂ) * (B i j + B j i) else 0
  map_add' B C := by
    ext i j
    by_cases hij : p i j <;> simp [hij] <;> ring
  map_smul' z B := by
    ext i j
    by_cases hij : p i j <;> simp [hij] <;> ring

include hp in
theorem supportedSymmetricProjection_mem (B : M) :
    supportedSymmetricProjection p B ∈ supportedSymmetricMatrices p := by
  constructor
  · apply Matrix.IsSymm.ext
    intro i j
    change (if p j i then (1 / 2 : ℂ) * (B j i + B i j) else 0) =
      if p i j then (1 / 2 : ℂ) * (B i j + B j i) else 0
    by_cases hij : p i j
    · have hji := (hp i j).mp hij
      simp [hij, hji, add_comm]
    · have hji : ¬ p j i := fun h ↦ hij ((hp i j).mpr h)
      simp [hij, hji]
  · intro i j hij
    simp [supportedSymmetricProjection, hij]

theorem supportedSymmetricProjection_eq (B : supportedSymmetricMatrices p) :
    supportedSymmetricProjection p B.val = B.val := by
  ext i j
  change (if p i j then (1 / 2 : ℂ) * (B.val i j + B.val j i) else 0) = B.val i j
  have hB : B.val j i = B.val i j := congrArg (fun A : M ↦ A i j) B.property.1.eq
  by_cases hij : p i j
  · rw [if_pos hij, hB]
    ring
  · rw [if_neg hij, B.property.2 i j hij]

private theorem symmetricDiagonalAction_entry (v : I → ℂ) (B : M) (i j : I) :
    symmetricMatrixAmbientAction (Matrix.diagonal v) B i j = (v i + v j) * B i j := by
  simp only [symmetricMatrixAmbientAction, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.add_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

def supportedSymmetricCartanAction (v : I → ℂ) :
    Module.End ℂ (supportedSymmetricMatrices p) :=
  (symmetricMatrixAmbientAction (Matrix.diagonal v)).restrict (by
    intro B hB
    refine ⟨symmetricMatrixAction_preserves _ ⟨B, hB.1⟩, ?_⟩
    intro i j hij
    rw [symmetricDiagonalAction_entry, hB.2 i j hij, mul_zero])

include hp in
private theorem symmetric_mask_sum (v : I → ℂ) :
    (∑ i, ∑ j, if p i j then v j else 0) =
      ∑ i, ∑ j, if p i j then v i else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : p i j
  · simp [hij, (hp i j).mp hij]
  · have hji : ¬ p j i := fun h ↦ hij ((hp i j).mpr h)
    simp [hij, hji]

include hp in
/-- The full trace, including the doubled diagonal weights, is determined
by the allowed positions in each row. -/
theorem supportedSymmetricCartanAction_trace (v : I → ℂ) :
    LinearMap.trace ℂ (supportedSymmetricMatrices p) (supportedSymmetricCartanAction p v) =
      ∑ i, (((Finset.univ.filter (p i)).card : ℂ) + if p i i then 1 else 0) * v i := by
  let G := (symmetricMatrixAmbientAction (Matrix.diagonal v)).comp (supportedSymmetricProjection p)
  have hG (B : M) : G B ∈ supportedSymmetricMatrices p := by
    have hB := supportedSymmetricProjection_mem p hp B
    refine ⟨symmetricMatrixAction_preserves _ ⟨_, hB.1⟩, ?_⟩
    intro i j hij
    change symmetricMatrixAmbientAction (Matrix.diagonal v) (supportedSymmetricProjection p B) i j = 0
    rw [symmetricDiagonalAction_entry, hB.2 i j hij, mul_zero]
  have hr : G.restrict (fun B _ ↦ hG B) = supportedSymmetricCartanAction p v := by
    apply LinearMap.ext
    intro B
    apply Subtype.ext
    change symmetricMatrixAmbientAction (Matrix.diagonal v) (supportedSymmetricProjection p B.val) =
      symmetricMatrixAmbientAction (Matrix.diagonal v) B.val
    rw [supportedSymmetricProjection_eq]
  have ht := LinearMap.trace_restrict_eq_of_forall_mem (supportedSymmetricMatrices p) G hG
  rw [hr] at ht
  rw [ht, matrixEnd_trace]
  have hd (i j : I) :
      G (Matrix.single i j 1) i j =
        (1 / 2 : ℂ) * (if p i j then v i + v j else 0) +
          if i = j then (if p i i then v i else 0) else 0 := by
    change symmetricMatrixAmbientAction (Matrix.diagonal v)
      (supportedSymmetricProjection p (Matrix.single i j 1)) i j = _
    rw [symmetricDiagonalAction_entry]
    by_cases hij : i = j
    · subst j
      by_cases hi : p i i <;> simp [supportedSymmetricProjection, hi] <;> ring
    · by_cases hi : p i j <;>
        simp [supportedSymmetricProjection, hi, hij, Ne.symm hij] <;> ring
  simp_rw [hd]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hs :
      (∑ i, ∑ j, if p i j then v i + v j else 0) =
        2 * ∑ i, ∑ j, if p i j then v i else 0 := by
    have hadd (i j : I) : (if p i j then v i + v j else 0) =
        (if p i j then v i else 0) + (if p i j then v j else 0) := by
      by_cases h : p i j <;> simp [h]
    simp_rw [hadd, Finset.sum_add_distrib]
    rw [symmetric_mask_sum p hp v]
    ring
  rw [hs]
  have hc (i : I) :
      (∑ j, if p i j then v i else 0) =
        ((Finset.univ.filter (p i)).card : ℂ) * v i := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [hc]
  have hhalf (z : ℂ) : (1 / 2 : ℂ) * (2 * z) = z := by ring
  rw [hhalf]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : p i i <;> simp [hi] <;> ring

end ClassicalFPP.SectionFour
