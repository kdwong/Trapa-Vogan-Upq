import AlgebraicFPP.Symplectic.MatrixVermaScalar
import ClassicalFPP.SectionFourMatrixParameterPermutation
import Mathlib.Data.Fin.Tuple.Sort

/-! The full permutation orbit of a unitary infinitesimal character. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
open Representations

/-- Two lists of coordinates have the same entries with multiplicities
if and only if a permutation of the index set identifies the tuples. -/
theorem exists_reindex_of_perm {n : ℕ} (x y : Fin n → ℝ)
    (h : (List.ofFn y).Perm (List.ofFn x)) :
    ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  have he : y ∘ Tuple.sort y = x ∘ Tuple.sort x := by
    apply List.ofFn_injective
    exact (((Tuple.sort y).ofFn_comp_perm y).trans
      (h.trans ((Tuple.sort x).ofFn_comp_perm x).symm)).eq_of_pairwise'
        (Tuple.monotone_sort y).sortedLE_ofFn.pairwise
        (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
  refine ⟨(Tuple.sort y).symm.trans (Tuple.sort x),?_⟩
  funext i
  have ha := congrFun he ((Tuple.sort y).symm i)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,Equiv.trans_apply] using ha

/-- For a nonzero representation the defining matrix central character
recognizes the entire permutation orbit, including repeated coordinates. -/
theorem character_iff_permutation (C : UnitaryMatrixCoordinates F)
    (X : Representations.{0} P) [Nontrivial X.V] (Λ ν : Fin (p + q) → ℝ)
    (hΛ : C.HasMatrixInfinitesimalCharacter X Λ) :
    C.HasMatrixInfinitesimalCharacter X ν ↔ (List.ofFn ν).Perm (List.ofFn Λ) := by
  let π := lowerCartanProjection (p + q)
  have hπ := lowerCartanProjection_spec (p + q)
  have h := unitaryMatrixInfinitesimalCharacter_projection C X Λ π hπ hΛ
  constructor
  · intro hν
    obtain ⟨v,hv⟩ := exists_ne (0 : X.V)
    obtain ⟨σ,he⟩ := matrixShifted_parameter_permutation (p + q)
      (C.matrixAction X) v hv (fun i ↦ (Λ i : ℂ)) (fun i ↦ (ν i : ℂ)) π hπ h
      (unitaryMatrixInfinitesimalCharacter_projection C X ν π hπ hν)
    have eq : ν = Λ ∘ σ := funext fun i ↦ Complex.ofReal_injective (he i).symm
    rw [eq]
    exact σ.ofFn_comp_perm Λ
  intro hp
  obtain ⟨σ,rfl⟩ := exists_reindex_of_perm Λ ν hp
  apply unitaryMatrixInfinitesimalCharacter_of_projection C X
  change HasInfinitesimalCharacter (C.matrixAction X)
    (matrixShiftedCartanCharacter (p + q) π ((fun i ↦ (Λ i : ℂ)) ∘ σ))
  rw [← matrixShiftedCartanCharacter_permutation _ π hπ]
  exact h

end UnitaryMatrixCoordinates

end ClassicalFPP
