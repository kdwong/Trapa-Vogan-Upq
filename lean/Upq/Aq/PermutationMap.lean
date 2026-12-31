import Upq.Aq.OrderedPermutation
import Upq.Aq.LeviReductive
import Upq.Aq.PowerModule
import Upq.Aq.Section

/-! # The isomorphisms of pairs attached to a block permutation -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv RationalComodule WithConv
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Matching
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] AlgHom.convGroup
variable {p q : ℕ} {I J : Columns} {G : UnitaryPair p q}
  {P : Parabolic G I} {Q : Parabolic G J} (d : Matching P Q)

def change : G.g ≃ₗ⁅ℂ⁆ G.g :=
  (G.coords.lie.trans (Matrix.reindexLieEquiv d.π.symm)).trans G.coords.lie.symm

theorem entries (x : G.g) :
    G.coords.lie (d.change x) = (G.coords.lie x).submatrix d.π d.π := by
  simp [change,Matrix.reindexLieEquiv_apply,Matrix.reindex_apply]

theorem invert (x : G.g) : d.symm.change (d.change x) = x := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie _
  rw [entries,entries]
  ext i j
  change G.coords.lie x (d.π (d.π.symm i)) (d.π (d.π.symm j)) = _
  rw [apply_symm_apply,apply_symm_apply]

theorem reverse (x : G.g) : d.change (d.symm.change x) = x := d.symm.invert x

theorem inner (x : G.g) :
    atPoint (Rows.permutation G d.top d.bot).ofConv G.pair.adjoint x = d.change x := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie _
  rw [MatrixPair.adjoint,entries,Rows.permutation_inverse,Rows.permutation_matrix,
    Rows.permutation_matrix]
  change d.π.permMatrix ℂ * G.coords.lie x * Perm.permMatrix ℂ d.π.symm = _
  simp only [Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  rfl

def levi : Q.levi →ₗ⁅ℂ⁆ P.levi :=
  let f := d.change.toLieHom.comp Q.levi.incl
  { f.toLinearMap.codRestrict P.levi.toSubmodule (fun x ↦ by
    apply (P.levi_entries _).mpr
    intro i j h
    change G.coords.lie (d.change x.val) i j = 0
    rw [entries]
    exact (Q.levi_entries x.val).mp x.property _ _ (mt (d.equal i j).mpr h)) with
    map_lie' {x y} := Subtype.ext (f.map_lie x y) }

def parabolic : Q.N.parabolic →ₗ⁅ℂ⁆ P.N.parabolic :=
  let f := d.change.toLieHom.comp Q.N.parabolic.incl
  { f.toLinearMap.codRestrict P.N.parabolic.toSubmodule (fun x ↦ by
    apply (P.parabolic_entries _).mpr
    intro i j h
    change G.coords.lie (d.change x.val) i j = 0
    rw [entries]
    exact (Q.parabolic_entries x.val).mp x.property _ _ ((d.lt j i).mp h)) with
    map_lie' {x y} := Subtype.ext (f.map_lie x y) }

theorem projection (x : Q.N.parabolic) :
    P.N.projection (d.parabolic x) = d.levi (Q.N.projection x) := by
  apply Subtype.ext
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie (d.change (Q.N.projection x).val)
  ext i j
  rw [P.projection_entries,entries,Matrix.submatrix_apply,Q.projection_entries]
  simp only [d.equal,show (d.parabolic x).val = d.change x.val from rfl,
    entries,Matrix.submatrix_apply]

def compact : P.B →ₐc[ℂ] Q.B :=
  let h := ((GroupMatrix.unitary G).map Q.realized.restrict).restrict d.π d.π.injective
    (fun i j h ↦ (h (d.π.surjective j)).elim)
  let hs : Rows.splits (p := p) (q := q)
      ((G.coords.compactCoordinateMatrix.map Q.realized.restrict).submatrix d.π d.π) := by
    intro i j h
    rw [Matrix.submatrix_apply,Matrix.map_apply,Rows.unitary G _ _
      (by rw [d.side,d.side]; exact h),map_zero]
  (P.realized.descend (Rows.coordinate h hs G) (by
    intro i j hij
    rw [Rows.coordinate_entry]
    exact Q.realized.off _ _ (mt (d.equal i j).mpr hij))).val

theorem compact_entry (i j) :
    d.compact (P.realized.restrict (G.coords.compactCoordinateMatrix i j)) =
      Q.realized.restrict (G.coords.compactCoordinateMatrix (d.π i) (d.π j)) := by
  unfold compact
  exact ((P.realized.descend _ _).property _).trans (Rows.coordinate_entry _ _ _ _ _)

theorem tangent (D : AlgebraicGroupLieAlgebra ℂ Q.B) :
    d.levi (Q.pair.inclusion D) = P.pair.inclusion (coordinateTangentMap d.compact D) := by
  apply Subtype.ext
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (d.change (Q.pair.inclusion D).val) = G.coords.lie _
  rw [entries,Q.tangent_inclusion,P.tangent_inclusion]
  ext i j
  change G.coords.lie (Q.realized.ambient.inclusion D) (d.π i) (d.π j) =
    G.coords.lie (P.realized.ambient.inclusion _) i j
  rw [Q.realized.ambient_entries,P.realized.ambient_entries,
    coordinateTangentMap_functional,LinearMap.comp_apply]
  exact congrArg (tangentFunctional Q.B D) (d.compact_entry _ _).symm

def mapPair : PairMap Q.N.ambientPair P.N.ambientPair where
  coordinate := d.compact
  lie := d.change.toLieHom
  compatibility D := by
    rw [← Q.levi_inclusion,← P.levi_inclusion]
    exact congrArg Subtype.val (d.tangent D)

end Upq.Aq.Pf.Matching
end
