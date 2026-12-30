import AlgebraicFPP.UnitaryBlockWeights
import Upq.Connected
import Upq.Aq.InducingLine
import Upq.Aq.Extension

/-! # The middle block in the three-factor extension -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns}

namespace Nest
variable {r s : ℕ}

namespace Within
variable {d : Layout J r s} {k : Fin J.length} (u : Within d k p q)

theorem member (i : Fin (p+q)) : d.block (u.idx i) = k := (u.range _).mp ⟨_,rfl⟩

theorem off (i : Fin (p+q)) (j : Fin (r+s)) (hj : j ∉ Set.range u.idx) :
    d.block (u.idx i) ≠ d.block j :=
  fun he ↦ hj ((u.range _).mpr (he.symm.trans (u.member i)))

end Within

end Nest

abbrev ColumnEmbedding (d : Layout J p q) (k : Fin J.length) :=
  Nest.Within d k J[k].r J[k].s

open Rows

open private ClassicalFPP.UnitaryBlockDatum.rowAxis_inj from AlgebraicFPP.UnitaryAxisNumbering in
/-- The increasing numbering of a row of a block. -/
def Middle.axes (v : Fin m → Fin n) (k : Fin n)
    (hc : (Finset.univ.filter fun i ↦ v i = k).card = p) :
    Fin p ≃ {i // v i = k} :=
  Equiv.ofBijective (fun i ↦ ⟨UnitaryBlockDatum.rowAxis v k hc i,
    UnitaryBlockDatum.rowAxis_block v k hc i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ ClassicalFPP.UnitaryBlockDatum.rowAxis_inj v k hc
        (congrArg (fun y : {i // v i = k} ↦ y.val) h),
        by rw [Fintype.card_fin,Fintype.card_subtype,hc]⟩)

theorem factors {p' q' : ℕ} (d : Layout J p' q') (k : Fin J.length) :
    Nonempty (ColumnEmbedding d k) := by
  let a := Middle.axes d.top k (d.top_count k)
  let b := Middle.axes d.bot k (d.bot_count k)
  let e : Fin (J[k].r+J[k].s) ≃ {j // d.block j = k} :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr a b).trans
      ((Equiv.subtypeSum (p := fun i ↦ Sum.elim d.top d.bot i = k)).symm.trans
        (Equiv.subtypeEquiv finSumFinEquiv (by simp [Layout.block]))))
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i ↦ ?_,fun j ↦ ?_⟩
  · change (e i).val.val < p' ↔ i.val < J[k].r
    apply by_rows i
    · intro x
      simp only [e,first,Equiv.trans_apply,Equiv.symm_apply_apply]
      exact iff_of_true (first_lt (q := q') (a x).val) (first_lt _)
    intro y
    simp only [e,second,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact iff_of_false (not_lt.mpr (le_second (p := p') (b y).val)) (not_lt.mpr (le_second _))
  change j ∈ Set.range (Subtype.val ∘ e) ↔ _
  rw [e.surjective.range_comp,Subtype.range_val_subtype]
  rfl

/-! ## The projection and tensor product for any distinguished block -/

namespace Nest.Within
variable {p' q' : ℕ} {d : Layout J p' q'} {k : Fin J.length}
  (s : Nest.Within d k p q)

/-! ## Projection to one factor of the Levi pair -/

variable (G : UnitaryPair p q) {H : UnitaryPair p' q'}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B] (L : Realized d H B)
attribute [local instance] AlgHom.convGroup

abbrev matrixLie : d.diag H →ₗ⁅ℂ⁆ UnitaryMatrixLie p q :=
  d.factorLie H s.idx s.idx.injective s.off

def lieMap : d.diag H →ₗ⁅ℂ⁆ G.g :=
  G.coords.lie.symm.toLieHom.comp s.matrixLie

theorem matrix_lieMap (x : d.diag H) :
    G.coords.lie (s.lieMap G x) = (H.coords.lie x.val).submatrix s.idx s.idx :=
  G.coords.lie.apply_symm_apply _

def matrix : Matrix (Fin (p+q)) (Fin (p+q)) B :=
  (H.coords.compactCoordinateMatrix.map L.restrict).submatrix s.idx s.idx

theorem group : GroupMatrix (s.matrix L) := L.factor_group s.idx s.idx.injective s.off

theorem diagonal : splits (p := p) (q := q) (s.matrix L) := by
  intro i j h
  have he : ¬ ((s.idx i).val < p' ↔ (s.idx j).val < p') := by
    rw [s.rows,s.rows]
    exact h
  change L.restrict (H.coords.compactCoordinateMatrix (s.idx i) (s.idx j)) = _
  rw [Rows.unitary _ _ _ he,map_zero]

def coord : (ℂ ⊗[ℝ] G.A₀) →ₐc[ℂ] B := Rows.coordinate (s.group L) (s.diagonal L) G

theorem coord_entry (i j) :
    s.coord G L (G.coords.compactCoordinateMatrix i j) =
      L.restrict (H.coords.compactCoordinateMatrix (s.idx i) (s.idx j)) :=
  Rows.coordinate_entry _ _ _ i j

theorem compatible (D : AlgebraicGroupLieAlgebra ℂ B) :
    s.lieMap G (L.levi.inclusion D) = G.pair.inclusion (coordinateTangentMap (s.coord G L) D) := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie _
  rw [matrix_lieMap]
  ext i j
  rw [Matrix.submatrix_apply,MatrixPair.tangent,coordinateTangentMap_functional]
  change H.coords.lie (L.ambient.inclusion D) (s.idx i) (s.idx j) =
    tangentFunctional B D (s.coord G L (G.coords.compactCoordinateMatrix i j))
  rw [s.coord_entry,L.ambient_entries]

abbrev points := Representations.restrictCompactPoints (coordinatePairRestriction G.pair (s.coord G L))

theorem point_matrix (b : WithConv (B →ₐ[ℂ] ℂ)) :
    unitaryCoordinatePointMatrix G.coords (s.points G L b) = (L.matrix b).submatrix s.idx s.idx := by
  ext i j
  exact congrArg b.ofConv (s.coord_entry G L i j)

theorem adjoint (b : B →ₐ[ℂ] ℂ) (x : d.diag H) :
    s.lieMap G (atPoint b L.levi.adjoint x) =
      atPoint (b.comp (s.coord G L).toAlgHom) G.pair.adjoint (s.lieMap G x) := by
  let := finiteTangent L.levi
  exact pairCoordinate_adjoint_of_connected G.pair L.levi (s.coord G L) (s.lieMap G)
    L.separates L.connected G.algebraic.adjoint_differential L.leviPresentation.adjoint_differential
    (s.compatible G L) b x

variable (X : Representations.{0} G.pair)

def pull : Representations.{0} L.levi :=
  pairCoordinateTransport G.pair L.levi (s.coord G L) (s.lieMap G)
    (s.compatible G L) (s.adjoint G L) L.separates X

def product : Representations.{0} L.levi :=
  pairCharacterTwist L.char (s.pull G L X)

theorem product_action (x : d.diag H) (v : X.V) :
    (s.product G L X).action x v =
    X.action (G.coords.lie.symm ((H.coords.lie x.val).submatrix s.idx s.idx)) v +
      d.traces (H.coords.lie x.val) • v := by
  refine (pairCharacterTwist_action L.char (s.pull G L X) x v).trans ?_
  rw [L.char_differential]
  rfl

theorem product_point (b : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint b (s.product G L X).coaction v = d.determinants (L.matrix (toConv b)) •
      atPoint (b.comp (s.coord G L).toAlgHom) X.coaction v := by
  refine (pairCharacterTwist_atPoint L.char (s.pull G L X) b v).trans ?_
  have h : (s.pull G L X).coaction = corestrictRationalComodule (s.coord G L).toCoalgHom X.coaction :=
    pairCoordinateTransport_coaction G.pair L.levi (s.coord G L) (s.lieMap G)
      (s.compatible G L) (s.adjoint G L) L.separates X
  rw [L.char_point, h]
  exact congrArg (fun w : X.V ↦ d.determinants (L.matrix (toConv b)) • w)
    (pairCoordinate_corestrict_atPoint (s.coord G L) X.coaction b v)

theorem product_spec : Product G L.parabolic s X (s.product G L X) := by
  refine ⟨LinearEquiv.refl ℂ X.V,s.product_action G L X,?_⟩
  intro b
  exact ⟨b.comp (s.coord G L).toAlgHom,s.point_matrix G L (toConv b),s.product_point G L X b⟩

end Nest.Within

/-! ## The middle block of the three-factor extension -/

namespace Middle
open Rows
variable {p' q' : ℕ} {e : ℤ} {hn : 0 < p+q} {ha : 0 < m+n}
  {d : Layout (frame p q m n e hn ha) p' q'}
  (s : Middle e hn ha d)

theorem exists_middle (d : Layout (frame p q m n e hn ha) p' q') :
    Nonempty (Middle e hn ha d) := factors d (mid e hn ha)

theorem member_val (i) : (d.block (s.idx i)).val = 1 := congrArg Fin.val (s.member i)

theorem range_val (j) : j ∈ Set.range s.idx ↔ (d.block j).val = 1 := (s.range j).trans Fin.ext_iff

variable (G : UnitaryPair p q) {H : UnitaryPair p' q'}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B] (L : Realized d H B)
  (X : Representations.{0} G.pair)
attribute [local instance] AlgHom.convGroup

theorem action : Product e hn ha G H L.parabolic X (s.product G L X) :=
  ⟨s,s.product_spec G L X⟩

theorem extendsBy :
    ExtendsBy e hn ha G H X
      ((L.parabolic.N.rightInductionFunctor H.algebraic.preservesBracket L.parabolic.N.degree).obj
        (s.product G L X)) :=
  ⟨L.parabolic,_,s.action G L X,⟨CategoryTheory.Iso.refl _⟩⟩

end Middle

theorem frame_signature (e : ℤ) (hn : 0 < p+q) (ha : 0 < m+n) :
    Signature (frame p q m n e hn ha) (p+2*m) (q+2*n) := by
  simp [Signature,frame,upper,lower]
  omega

theorem extension_exists (e : ℤ) (hn : 0 < p+q) (ha : 0 < m+n)
    (G : UnitaryPair p q) (H : UnitaryPair (p+2*m) (q+2*n))
    (X : Representations.{0} G.pair) :
    ∃ Y, ExtendsBy e hn ha G H X Y := by
  obtain ⟨d⟩ := Layout.of_signature (frame_signature e hn ha)
  obtain ⟨s⟩ := Middle.exists_middle d
  obtain ⟨_,_,_,⟨L⟩⟩ := d.exists_realized H
  exact ⟨_,s.extendsBy G L X⟩

end Upq.Aq

end
