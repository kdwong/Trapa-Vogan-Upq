import AlgebraicFPP.UnitaryCompactBlockGrading
import ClassicalFPP.SectionFourUnitaryBlockSites
import Upq.Aq.Induction
import ClassicalFPP.SectionSixUnitaryDefiningPair
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.SectionFourHomDifferential

/-! # The compact group of an ordered block decomposition -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

open Finset

/-- Count the coordinates belonging to a specified collection of blocks. -/
theorem Layout.fiber_card (v : Fin m → Fin n) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter fun i ↦ P (v i)).card =
      ∑ k, if P k then (univ.filter fun i ↦ v i = k).card else 0 := by
  apply Nat.cast_injective (R := ℝ)
  rw [← unitaryFiberCardSum,Nat.cast_sum]
  simp

theorem Blocks.size_sum (f : Fin m → Fin n) (s : Fin n → ℕ)
    (hs : ∀ k, (univ.filter fun i ↦ f i = k).card = s k) :
    ∑ k, s k = m := by
  simpa [hs] using (Layout.fiber_card f (fun _ ↦ True)).symm

namespace Layout

theorem column_sum (J : Columns) (f : Column → ℕ) :
    ∑ i : Fin J.length, f J[i] = (J.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn fun i ↦ f (J.get i)).sum = _
  rw [List.ofFn_comp' J.get f,List.ofFn_get]

theorem signature (d : Layout J p q) : Signature J p q := by
  unfold Signature upper lower
  rw [← column_sum,← column_sum]
  exact ⟨Blocks.size_sum d.top _ d.top_count,Blocks.size_sum d.bot _ d.bot_count⟩

theorem arrange (J : Columns) (f : Column → ℕ) (hp : (J.map f).sum = p) :
    ∃ v : Fin p → Fin J.length, ∀ k, (univ.filter fun i ↦ v i = k).card = f J[k] := by
  let A := Σ i : Fin J.length, Fin (f J[i])
  have he : Fintype.card (Fin p) = Fintype.card A := by
    simp only [A,Fintype.card_sigma,Fintype.card_fin,column_sum,hp]
  let e := Fintype.equivOfCardEq he
  refine ⟨fun i ↦ (e i).1,fun k ↦ ?_⟩
  rw [← Nat.cast_id ((univ.filter _).card),← sum_boole,
    Equiv.sum_comp e (fun i ↦ if i.1 = k then (1:ℕ) else 0)]
  unfold A
  rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem k (mem_univ _)]
  · simp
  intro i _ hi
  simp [hi]

theorem of_signature (h : Signature J p q) : Nonempty (Layout J p q) := by
  obtain ⟨x,hx⟩ := arrange J Column.r h.1
  obtain ⟨y,hy⟩ := arrange J Column.s h.2
  exact ⟨x,y,hx,hy⟩

theorem finite_type (G : UnitaryPair p q) : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] G.A₀) := by
  let := G.algebraic.pair.group.finiteType
  exact Algebra.FiniteType.of_surjective G.algebraic.coord.symm.toBialgHom.toAlgHom
    G.algebraic.coord.symm.surjective

end Layout

/-! ## The rational adjoint action and its differential -/

namespace MatrixPair
variable (G : UnitaryPair p q)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀
attribute [local instance] AlgHom.convGroup

theorem adjoint (k : WithConv (𝒜 →ₐ[ℂ] ℂ)) (x : G.g) :
    G.coords.lie (atPoint k.ofConv G.pair.adjoint x) =
      unitaryCoordinatePointMatrix G.coords k * G.coords.lie x *
        unitaryCoordinatePointMatrix G.coords k⁻¹ :=
  UnitaryMatrixCoordinates.BlockRestrictions.adjoint_matrix (C := G.coords) k x

open private ClassicalFPP.SectionSix.unitaryCompactMatrix_tangent
  from ClassicalFPP.SectionSixBorelCharacterTangent in
theorem tangent (D : AlgebraicGroupLieAlgebra ℂ 𝒜) (i j : Fin (p+q)) :
    G.coords.lie (G.pair.inclusion D) i j =
      tangentFunctional 𝒜 D (G.coords.compactCoordinateMatrix i j) :=
  congrArg (fun M : UnitaryMatrixLie p q ↦ M i j)
    (ClassicalFPP.SectionSix.unitaryCompactMatrix_tangent (C := G.coords) D).symm

end MatrixPair

end Upq.Aq

end
