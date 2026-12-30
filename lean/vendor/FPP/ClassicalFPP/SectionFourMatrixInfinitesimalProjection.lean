import ClassicalFPP.SectionFourMatrixVermaCartanCharacter
import ClassicalFPP.SectionFourMatrixHighestComparison

/-! Exact Cartan evaluation of the scalar in the matrix infinitesimal character. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ M
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The diagonal character associated with an arbitrary complex row. -/
def matrixCartanLieCharacter (η : Fin n → ℂ) : matrixDiagonalLie n →ₗ⁅ℂ⁆ ℂ :=
  { matrixRowWeight n η with
    map_lie' := by
      intro H K
      have hz : ⁅H, K⁆ = 0 := Subtype.ext (matrix_lie_eq_zero_of_isDiag H.property K.property)
      change matrixRowWeight n η ⁅H, K⁆ = ⁅matrixRowWeight n η H, matrixRowWeight n η K⁆
      rw [hz, map_zero]
      change 0 = _ * _ - _ * _
      ring }

/-- Ordinary enveloping evaluation at the specified diagonal row. -/
def matrixCartanEvaluation (η : Fin n → ℂ) :
    UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie n) →ₐ[ℂ] ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ (matrixCartanLieCharacter n η)

/-- The lower-left PBW congruence characterizing the Cartan projection
opposite to the standard upper highest-weight Borel. -/
def IsMatrixLowerCartanProjection
    (π : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie n)) : Prop :=
  ∀ z : Subalgebra.center ℂ U,
    z.val - TauCeti.UniversalEnvelopingAlgebra.map ℂ (matrixDiagonalLie n).incl (π z) ∈
      Submodule.span ℂ {u : U | ∃ (X : matrixLowerStrictLie n) (v : U), u = ι (X : M) * v}

private theorem matrix_relations_annihilate_generator (η : Fin n → ℂ)
    (u : U) (hu : u ∈ matrixHighestWeightRelations η) :
    u • compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n η) 1 = 0 := by
  let v := compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n η) 1
  have hupper (X : matrixUpperLie n) : (ι (X : M) : U) • v = matrixUpperWeight n η X • v := by
    have he := compactLieInducedGenerator_intertwines
      (matrixUpperLie n) (matrixUpperScalarAction n η) X 1
    change (ι (X : M) : U) • v =
      compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n η)
        (matrixUpperWeight n η X • (1 : ℂ)) at he
    exact he.trans ((compactLieInducedGenerator (matrixUpperLie n)
      (matrixUpperScalarAction n η)).map_smul _ _)
  have hdiag (i : Fin n) : (ι (Matrix.single i i (1 : ℂ)) : U) • v = η i • v := by
    have he := hupper ((matrixDiagonalLie n).inclusion
      (matrixDiagonal_le_upper n) (matrixDiagonalUnit n i))
    change (ι (matrixDiagonalUnit n i : M) : U) • v =
      matrixRowWeight n η (matrixDiagonalUnit n i) • v at he
    simpa only [matrixDiagonalUnit_coe, matrixRowWeight_diagonalUnit] using he
  change u • v = 0
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · intro u hu
    rcases hu with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · let X : matrixUpperLie n := ⟨Matrix.single i j 1, by
        intro k l hlk
        rw [Matrix.single_apply]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          exact False.elim (hij.asymm hlk)
        · rfl⟩
      have hw : matrixUpperWeight n η X = 0 := by
        change (∑ k, η k * (Matrix.single i j (1 : ℂ)) k k) = 0
        apply Finset.sum_eq_zero
        intro k _
        change η k * (Matrix.single i j (1 : ℂ)) k k = 0
        rw [Matrix.single_apply]
        split_ifs with h
        · exact False.elim (hij.ne (h.1.trans h.2.symm))
        · exact mul_zero _
      exact (hupper X).trans (by rw [hw, zero_smul])
    · rw [sub_smul, hdiag, algebraMap_smul, sub_self]
  · exact zero_smul _ _
  · intro a b _ _ ha hb
    rw [add_smul, ha, hb, add_zero]
  · intro a b _ hb
    rw [smul_eq_mul, mul_smul, hb, smul_zero]

/-- The defining upper highest-weight relations are proper at every complex row. -/
theorem matrixHighestWeightRelations_one_not_mem (η : Fin n → ℂ) :
    (1 : U) ∉ matrixHighestWeightRelations η := by
  obtain ⟨l, hl, _, _⟩ := matrixVerma_highest_coefficient n η
  intro h
  have hz := matrix_relations_annihilate_generator n η 1 h
  rw [one_smul] at hz
  have he := congrArg l hz
  rw [hl, map_zero] at he
  exact one_ne_zero he

/-- A central scalar represented modulo the actual upper Verma relations
is precisely evaluation of the opposite Cartan projection at its highest row. -/
theorem matrix_central_relation_scalar_eq (η : Fin n → ℂ)
    (π : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie n))
    (hπ : IsMatrixLowerCartanProjection n π) (z : Subalgebra.center ℂ U) (c : ℂ)
    (hz : z.val - algebraMap ℂ U c ∈ matrixHighestWeightRelations η) :
    c = matrixCartanEvaluation n η (π z) := by
  let v := compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n η) 1
  obtain ⟨l, hl, hcartan, hlower⟩ := matrixVerma_highest_coefficient n η
  have hscalar : z.val • v = c • v := by
    have h := matrix_relations_annihilate_generator n η _ hz
    rw [sub_smul, algebraMap_smul, sub_eq_zero] at h
    exact h
  let A : U →ₐ[ℂ] Module.End ℂ (matrixVerma n η) := Algebra.lsmul ℂ ℂ (matrixVerma n η)
  let d := A.toLieHom.comp (ι : M →ₗ⁅ℂ⁆ U)
  have hd : UniversalEnvelopingAlgebra.lift ℂ d = A :=
    ((UniversalEnvelopingAlgebra.lift_unique ℂ d A).mp rfl).symm
  have he := enveloping_evaluation_of_positive_congruence
    (matrixDiagonalLie n) (matrixLowerStrictLie n) d l (matrixCartanLieCharacter n η)
    (fun X x ↦ hlower X x) (fun H x ↦ hcartan H x) z.val (π z) (hπ z) v
  rw [hd] at he
  change l (z.val • v) = matrixCartanEvaluation n η (π z) • l v at he
  rw [hscalar, map_smul, hl, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at he
  exact he

section Unitary

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}

/-- The supplied matrix infinitesimal character has exactly the Cartan
projection character at Λ−ρ for the standard upper Borel. -/
theorem unitaryMatrixInfinitesimalCharacter_projection
    (C : UnitaryMatrixCoordinates F) (X : Representations.{u} P) (Λ : Fin (p + q) → ℝ)
    (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (UnitaryMatrixLie p q)) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie (p + q)))
    (hπ : IsMatrixLowerCartanProjection (p + q) π)
    (hX : C.HasMatrixInfinitesimalCharacter X Λ) :
    let η : Fin (p + q) → ℂ := fun i ↦
      (Λ i : ℂ) - (((p + q : ℕ) : ℂ) - 1 - 2 * ((i : ℕ) : ℂ)) / 2
    HasInfinitesimalCharacter (C.matrixAction X) ((matrixCartanEvaluation (p + q) η).comp π) := by
  intro η z v
  obtain ⟨c, hc, hact⟩ := hX.2 z
  change UniversalEnvelopingAlgebra.lift ℂ (C.matrixAction X) z.val v =
    matrixCartanEvaluation (p + q) η (π z) • v
  rw [← matrix_central_relation_scalar_eq (p + q) η π hπ z c hc]
  exact hact v

end Unitary
end ClassicalFPP.SectionFour
