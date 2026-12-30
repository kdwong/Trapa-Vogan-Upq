import ClassicalFPP.SectionFourMatrixHighestLine
import ClassicalFPP.UnitaryBlockCharacters
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.OneSidedHarishChandraProjection

/-! The Cartan coefficient of the actual general linear Verma module. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ M
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private local instance : LinearOrder (MatrixLowerIndex n) :=
  LinearOrder.lift' (fun p : MatrixLowerIndex n ↦ finProdFinEquiv p.val)
    (finProdFinEquiv.injective.comp Subtype.val_injective)

/-- The highest coefficient in the actual upper Verma module has the
prescribed diagonal weight and annihilates every strictly lower action.
No nondegenerate Killing form on the general linear algebra is required. -/
theorem matrixVerma_highest_coefficient (η : Fin n → ℂ) :
    let v := compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n η) 1
    ∃ l : matrixVerma n η →ₗ[ℂ] ℂ, l v = 1 ∧
      (∀ (H : matrixDiagonalLie n) x,
        l ((ι (H : M) : U) • x) = matrixRowWeight n η H • l x) ∧
      ∀ (X : matrixLowerStrictLie n) x, l ((ι (X : M) : U) • x) = 0 := by
  intro v
  let A : U →ₐ[ℂ] Module.End ℂ (matrixVerma n η) := Algebra.lsmul ℂ ℂ (matrixVerma n η)
  obtain ⟨B, hB, hB₀, hw⟩ := exists_weight_basis_of_lie_induction_from_character
    (matrixDiagonalLie n) (matrixUpperLie n) (matrixDiagonal_le_upper n)
    (matrixUpperScalarAction n η) (matrixRowWeight n η) (matrixUpperScalarAction_diagonal n η)
    (matrixLowerStrictLie n).toSubmodule (matrix_triangular_isCompl n)
    (matrixLowerBasis n) (Module.finBasis ℂ (matrixUpperLie n))
    (matrixLowerWeight n) (matrixLowerBasis_weight n)
  let l := B.coord 0
  have hcartan (H : matrixDiagonalLie n) (x : matrixVerma n η) :
      l ((ι (H : M) : U) • x) = matrixRowWeight n η H • l x := by
    have he : l.comp (A (ι (H : M))) = matrixRowWeight n η H • l := by
      apply B.ext
      intro a
      change l ((ι (H : M) : U) • B a) = matrixRowWeight n η H • l (B a)
      rw [hw a H, map_smul]
      by_cases ha : a = 0
      · subst a; simp [l]
      · have hla : l (B a) = 0 := by
          change B.repr (B a) 0 = 0
          rw [B.repr_self, Finsupp.single_eq_of_ne' ha]
        rw [hla, smul_zero, smul_zero]
    exact LinearMap.congr_fun he x
  let H := matrixDiagonalHeight n
  have hneg (p : MatrixLowerIndex n) : (matrixLowerWeight n p H).re < 0 := by
    change (H.val p.val.1 p.val.1 - H.val p.val.2 p.val.2).re < 0
    simp only [H, matrixDiagonalHeight_entry, Complex.sub_re, Complex.neg_re, Complex.natCast_re]
    have hp : (p.val.2.val : ℝ) < p.val.1.val := by exact_mod_cast p.property
    linarith
  have hzero (x : matrixVerma n η) (c : ℂ)
      (hx : (ι (H : M) : U) • x = c • x) (hlt : c.re < (matrixRowWeight n η H).re) : l x = 0 := by
    have he := hcartan H x
    rw [hx, map_smul] at he
    by_contra hn
    have heq : c = matrixRowWeight n η H :=
      mul_right_cancel₀ hn (by simpa only [smul_eq_mul] using he)
    exact (ne_of_lt hlt) (congrArg Complex.re heq)
  have hsum (xs : List (MatrixLowerIndex n)) :
      ((xs.map fun p ↦ matrixLowerWeight n p H).sum).re ≤ 0 := by
    induction xs with
    | nil => simp
    | cons p xs ih => simpa using add_nonpos (hneg p).le ih
  have hnegBasis (p : MatrixLowerIndex n) : l.comp (A (ι (matrixLowerBasis n p : M))) = 0 := by
    apply B.ext
    intro a
    change l ((ι (matrixLowerBasis n p : M) : U) • B a) = 0
    rw [hB a]
    letI : Std.Total (fun p q : MatrixLowerIndex n ↦
        finProdFinEquiv p.val ≤ finProdFinEquiv q.val) :=
      ⟨fun p q ↦ le_total _ _⟩
    let xs : List (MatrixLowerIndex n) := a.toMultiset.sort
      (fun p q : MatrixLowerIndex n ↦ finProdFinEquiv p.val ≤ finProdFinEquiv q.val)
    have hv : (ι (H : M) : U) • v = matrixRowWeight n η H • v := by
      simpa [v, hB₀] using hw 0 H
    have he := enveloping_word_smul_eigenvalue (H : M) (fun p ↦ (matrixLowerBasis n p : M)) v
      (matrixRowWeight n η H) (fun p ↦ matrixLowerWeight n p H) hv
      (fun p ↦ matrixLowerBasis_weight n p H) (p :: xs)
    have hlt : (matrixRowWeight n η H + ((p :: xs).map fun p ↦ matrixLowerWeight n p H).sum).re <
        (matrixRowWeight n η H).re := by
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      linarith [hneg p, hsum xs]
    change l ((ι (matrixLowerBasis n p : M) : U) •
      (pbwMonomial ℂ M (fun p ↦ (matrixLowerBasis n p : M)) xs • v)) = 0
    apply hzero _ _ ?_ hlt
    simpa only [pbwMonomial_cons, mul_smul] using he
  refine ⟨l, ?_, hcartan, ?_⟩
  · change l (compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n η) 1) = 1
    rw [← hB₀]
    change B.repr (B 0) 0 = 1
    rw [B.repr_self, Finsupp.single_eq_same]
  · intro X x
    let F : matrixLowerStrictLie n →ₗ[ℂ] ℂ := l.comp
      ((A.toLinearMap.flip x).comp ((ι : M →ₗ⁅ℂ⁆ U).toLinearMap.comp
        (matrixLowerStrictLie n).incl.toLinearMap))
    have hF : F = 0 := by
      apply (matrixLowerBasis n).ext
      intro p
      exact LinearMap.congr_fun (hnegBasis p) x
    exact LinearMap.congr_fun hF X

end ClassicalFPP.SectionFour
