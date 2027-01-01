import Upq.Aq.BlockStage
import AlgebraicFPP.Symplectic.ClosedSubpairs
import ClassicalFPP.RelativeInflationActions
import Upq.Aq.ThetaSeries

/-! # Equivariance of the block projection and the nilradical -/

noncomputable section
open ClassicalFPP CategoryTheory TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.UnitaryMatrixCoordinates
open scoped Classical TensorProduct
namespace Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {G : UnitaryPair p q} {d : UnitaryBlockDatum p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  (Q : G.coords.BlockInductionCoordinates d B H)

theorem is_radical (x : Q.parabolic) :
    (x : G.g) ∈ Q.radical ↔ Q.projection x = 0 := by
  rw [Q.radical_entries]
  constructor
  · intro h
    apply Subtype.ext
    apply G.coords.lie.injective
    change G.coords.lie (Q.projection x).val = G.coords.lie 0
    rw [map_zero]
    ext i j
    rw [Q.projection_entries]
    split
    · exact h i j (by omega)
    rfl
  intro h i j hij
  rcases lt_or_eq_of_le (le_of_not_gt hij) with he|he
  · exact (Q.parabolic_entries _).mp x.property i j he
  have := Q.projection_entries x i j
  rw [h,if_pos he] at this
  change G.coords.lie 0 i j = _ at this
  rw [map_zero] at this
  exact this.symm

theorem off_diagonal (x : Q.parabolic) : (x : G.g) - (Q.projection x : G.g) ∈ Q.radical := by
  rw [Q.radical_entries]
  intro i j hij
  rw [map_sub,Matrix.sub_apply,Q.projection_entries]
  split
  · exact sub_self _
  rw [sub_zero]
  exact (Q.parabolic_entries _).mp x.property i j (by omega)

theorem projection_inclusion :
    Q.projection.comp Q.parabolicPair.inclusion = Q.leviPair.inclusion := by
  ext1 D
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie (Q.projection (Q.parabolicPair.inclusion D)).val =
    G.coords.lie (Q.leviPair.inclusion D).val
  ext i j
  rw [Q.projection_entries]
  split
  · have e : (Q.parabolicPair.inclusion D : G.g) = (Q.leviPair.inclusion D : G.g) :=
      (DFunLike.congr_fun Q.parabolic_inclusion.1 D).trans
        (DFunLike.congr_fun Q.levi_inclusion.1 D).symm
    rw [e]
  exact ((Q.levi_entries _).mp (Q.leviPair.inclusion D).property _ _ ‹_›).symm

theorem radical_point (k : B →ₐ[ℂ] ℂ) (v : Q.radical) :
    (atPoint k Q.radicalCoaction v : G.g) = atPoint k Q.ambientPair.adjoint (v : G.g) :=
  (atPoint_natural k Q.radical.incl.toLinearMap Q.radical_adjoint v).symm

theorem projection_adjoint :
    (Q.projection.toLinearMap.rTensor B).comp Q.parabolicPair.adjoint.coact =
      Q.leviPair.adjoint.coact.comp Q.projection.toLinearMap := by
  apply colinear_of_algebraicPoints Q.ambientPairPresentation.separates
  intro k x
  let y := atPoint k Q.parabolicPair.adjoint x
  let z := atPoint k Q.leviPair.adjoint (Q.projection x)
  have h : (y : G.g) - (z : G.g) ∈ Q.radical := by
    have hy : (y : G.g) = atPoint k Q.ambientPair.adjoint x.val :=
      Q.parabolic_inclusion.point k x
    have hz : (z : G.g) = atPoint k Q.ambientPair.adjoint (Q.projection x).val :=
      Q.levi_inclusion.point k _
    rw [hy,hz,← map_sub,← show (atPoint k Q.radicalCoaction ⟨_,off_diagonal Q x⟩ : G.g) =
      atPoint k Q.ambientPair.adjoint (x.val - (Q.projection x).val) from radical_point Q k _]
    exact Subtype.property _
  change Q.projection y = z
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie (Q.projection y).val = G.coords.lie z.val
  ext i j
  rw [Q.projection_entries]
  split
  · have hv := (Q.radical_entries _).mp h i j (by omega)
    rw [map_sub,Matrix.sub_apply] at hv
    exact sub_eq_zero.mp hv
  exact ((Q.levi_entries _).mp z.property _ _ ‹_›).symm

end Upq.Aq.BlockInduction
end
