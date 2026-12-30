import AlgebraicFPP.ConnectedCharacterDifferential
import Upq.Aq.Descend
import Upq.Aq.NestedProjection

/-! # Characters of the connected compact Levi are determined by their differentials -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q r s : ℕ} {A B I J U V : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
namespace Nest
open Finset Rows

section
variable (P : Parabolic G J)

theorem character_product {D E : Type} [CommRing D] [HopfAlgebra ℂ D]
    [CommRing E] [HopfAlgebra ℂ E] (f : D →ₐc[ℂ] P.B) (g : E →ₐc[ℂ] P.B)
    (a : GroupLike ℂ P.B) (b : GroupLike ℂ D) (c : GroupLike ℂ E)
    (h : ∀ X, tangentFunctional P.B X a =
      tangentFunctional D (coordinateTangentMap f X) b +
      tangentFunctional E (coordinateTangentMap g X) c) :
    (a : P.B) = f b * g c := by
  have hb := b.isGroupLikeElem_val.map f
  have hc := c.isGroupLikeElem_val.map g
  let := RowProjection.finite P
  refine congrArg (fun χ : GroupLike ℂ P.B ↦ (χ : P.B))
    (groupLike_eq_of_differential P.leviPresentation.separates P.realized.connected
      (η := a) (θ := ⟨_,hb.mul hc⟩) ?_)
  intro X
  change tangentFunctional P.B X a = tangentFunctional P.B X (f b * g c)
  rw [h,tangentFunctional_mul,hb.counit_eq_one,hc.counit_eq_one,mul_one,one_mul,
    coordinateTangentMap_functional,coordinateTangentMap_functional]
  rfl

abbrev tangent (D : AlgebraicGroupLieAlgebra ℂ P.B) :=
  P.N.parabolicPair.inclusion D

theorem tangent_matrix (D : AlgebraicGroupLieAlgebra ℂ P.B) (i j) :
    G.coords.lie (tangent P D).val i j =
      tangentFunctional P.B D (P.N.compact.coordinate (G.coords.compactCoordinateMatrix i j)) := by
  change G.coords.lie ((P.N.parabolic.incl.comp P.N.parabolicPair.inclusion) D) i j = _
  rw [P.N.parabolic_inclusion,P.N.compact.inclusion_eq,LieHom.comp_apply,MatrixPair.tangent,
    ← P.N.compact.tangent_eq]
  rfl

theorem char_diff (D : AlgebraicGroupLieAlgebra ℂ P.B) :
    tangentFunctional P.B D P.realized.char.value = P.layout.traces (G.coords.lie (tangent P D).val) := by
  have he : G.coords.lie (tangent P D).val = G.coords.lie (P.realized.levi.inclusion D).val := by
    ext i j
    exact (tangent_matrix P D i j).trans (P.realized.ambient_entries D i j).symm
  rw [← P.realized.char.tangent,P.realized.char_differential,he]
end

/-! ## Decomposition of the two compact characters under the quotient homomorphisms -/

namespace Segment.Agrees
variable {T : Segment p q} {P : Parabolic H T.fine} {Q : Parabolic H T.coarse}
  {R : Parabolic G T.inner} {u : Within Q.layout T.mid p q}
  (h : Agrees u P.layout.block R.layout.block)
include h


theorem characters :
    ∃ (f : Q.B →ₐc[ℂ] P.B) (g : R.B →ₐc[ℂ] P.B),
      (∀ a, f (Q.N.compact.coordinate a) = P.N.compact.coordinate a) ∧
      (∀ i j, g (R.N.compact.coordinate (G.coords.compactCoordinateMatrix i j)) =
        P.N.compact.coordinate (H.coords.compactCoordinateMatrix (u.idx i) (u.idx j))) ∧
      (P.realized.char.value : P.B) = f Q.realized.char.value * g R.realized.char.value ∧
      (P.N.determinant.value : P.B) = f Q.N.determinant.value * g R.N.determinant.value := by
  obtain ⟨f,g,hf,hg⟩ := h.compact
  have ho (D : AlgebraicGroupLieAlgebra ℂ P.B) :
      H.coords.lie (tangent Q (coordinateTangentMap f D)).val =
        H.coords.lie (tangent P D).val := by
    ext i j
    rw [tangent_matrix,tangent_matrix,coordinateTangentMap_functional]
    exact congrArg (tangentFunctional P.B D) (hf _)
  have hi (D : AlgebraicGroupLieAlgebra ℂ P.B) :
      G.coords.lie (tangent R (coordinateTangentMap g D)).val =
        (H.coords.lie (tangent P D).val).submatrix u.idx u.idx := by
    ext i j
    rw [tangent_matrix,Matrix.submatrix_apply,tangent_matrix,coordinateTangentMap_functional]
    exact congrArg (tangentFunctional P.B D) (hg i j)
  refine ⟨f,g,hf,hg,character_product P f g _ _ _ ?_,character_product P f g _ _ _ ?_⟩
  · intro D
    rw [char_diff,char_diff,char_diff,ho,hi]
    exact h.line _
  intro D
  rw [← P.N.determinant.tangent,← Q.N.determinant.tangent,← R.N.determinant.tangent,
    P.determinant,Q.determinant,R.determinant]
  unfold tangent at ho hi
  simp only [ho,hi,Matrix.submatrix_apply]
  exact h.normalizing (fun i ↦ H.coords.lie (tangent P D).val i i)

end Segment.Agrees

end Nest
end Upq.Aq

end
