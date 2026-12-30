import SharedGK.Modules.Structure
import Upq.Aq.Column
import Upq.Statement
import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.ExternalBottomLayerGoodRange

/-! # Cohomological induction for ordered signatures

The compact subgroup is cut out by the off-block entries. The projection
is block diagonal truncation. The normalized functor of ClassicalFPP
uses the determinant of its actual kernel and its actual compact degree. -/

noncomputable section
open CategoryTheory ClassicalFPP ClassicalFPP.SectionFour
open scoped TensorProduct

namespace Upq.Aq
variable {p q : ℕ}

/-- Detection of the zero object on its underlying module. -/
theorem zero_iff {A g : Type} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] (V : Representations.{0} P) :
    Limits.IsZero V ↔ Subsingleton V.V :=
  ⟨fun h ↦ ModuleCat.subsingleton_of_isZero ((Representations.forgetLinear (P := P)).map_isZero h),
    fun h ↦ (Limits.IsZero.iff_id_eq_zero V).mpr
      (Representations.hom_ext (LinearMap.ext fun _ ↦ h.elim _ _))⟩

/-- The distribution of the upper and lower coordinates among the factors. -/
structure Layout (J : Columns) (p q : ℕ) where
  top : Fin p → Fin J.length
  bot : Fin q → Fin J.length
  top_count : ∀ k, (Finset.univ.filter fun i ↦ top i = k).card = J[k].r
  bot_count : ∀ k, (Finset.univ.filter fun i ↦ bot i = k).card = J[k].s

namespace Layout
variable {J : Columns} (d : Layout J p q)

def block (i : Fin (p+q)) : Fin J.length :=
  Sum.elim d.top d.bot (finSumFinEquiv.symm i)

def compactIdeal (G : UnitaryPair p q) : Ideal (ℂ ⊗[ℝ] G.A₀) :=
  Ideal.span {f | ∃ i j, d.block i ≠ d.block j ∧ f = G.coords.compactCoordinateMatrix i j}

def traces (x : UnitaryMatrixLie p q) : ℂ :=
  ∑ i, (exponent J (d.block i) : ℂ) * x i i

def determinants (x : UnitaryMatrixLie p q) : ℂ :=
  ∏ k : Fin J.length,
    (x.submatrix (Subtype.val : {i // d.block i = k} → Fin (p+q)) Subtype.val).det ^
      exponent J k

end Layout

/-- The algebraic pair of the block Levi and the normalized induction
data in the given ambient pair. -/
structure Parabolic (G : UnitaryPair p q) (J : Columns) where
  layout : Layout J p q
  B : Type
  [ring : CommRing B]
  [hopf : HopfAlgebra ℂ B]
  levi : LieSubalgebra ℂ G.g
  pair : GKCoordinates B levi
  [leviPresentation : pair.Presentation]
  N : RelativeNormalizedInductionData G.pair pair
  onto : Function.Surjective N.compact.coordinate
  ideal : RingHom.ker N.compact.coordinate.toAlgHom.toRingHom = layout.compactIdeal G
  levi_entries : ∀ x, x ∈ levi ↔ ∀ i j, layout.block i ≠ layout.block j → G.coords.lie x i j = 0
  parabolic_entries : ∀ x, x ∈ N.parabolic ↔ ∀ i j,
    layout.block j < layout.block i → G.coords.lie x i j = 0
  projection_entries : ∀ x i j, G.coords.lie (N.projection x : G.g) i j =
    if layout.block i = layout.block j then G.coords.lie (x : G.g) i j else 0
  levi_inclusion : levi.incl.comp pair.inclusion = N.ambientPair.inclusion
  levi_adjoint : (levi.incl.toLinearMap.rTensor B).comp pair.adjoint.coact =
    N.ambientPair.adjoint.coact.comp levi.incl.toLinearMap

attribute [instance] Parabolic.ring Parabolic.hopf Parabolic.leviPresentation

namespace Parabolic
variable {G : UnitaryPair p q} {J : Columns} (P : Parabolic G J)

def character (Z : Representations.{0} P.pair) : Prop :=
  Module.finrank ℂ Z.V = 1 ∧
  (∀ x v, Z.action x v = P.layout.traces (G.coords.lie (x : G.g)) • v) ∧
  ∀ (k : P.B →ₐ[ℂ] ℂ) v, RationalComodule.atPoint k Z.coaction v =
    P.layout.determinants (G.coords.compactCoordinateMatrix.map
      (fun z ↦ k (P.N.compact.coordinate z))) • v

end Parabolic

/-- Isomorphism with the middle degree induction of the specified line. -/
def Induces (G : UnitaryPair p q) (J : Columns) (X : Representations.{0} G.pair) : Prop :=
  ∃ (P : Parabolic G J) (Z : Representations.{0} P.pair),
    P.character Z ∧ Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z)

def Presentation (G : UnitaryPair p q) (X : Representations.{0} G.pair) : Prop :=
  Nontrivial X.V ∧ ∃ J : Columns, Signature J p q ∧ Fair J ∧ Induces G J X

theorem Induces.transport {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
    {J : Columns} (h : Induces G J Y) (e : X ≅ Y) : Induces G J X := by
  obtain ⟨P,Z,hZ,⟨f⟩⟩ := h
  exact ⟨P,Z,hZ,⟨e.trans f⟩⟩

theorem Presentation.transport {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
    (h : Presentation G Y) (e : X ≅ Y) : Presentation G X := by
  obtain ⟨hn,J,hs,hf,ha⟩ := h
  exact ⟨(Representations.injective_of_mono e.inv).nontrivial, J,hs,hf,ha.transport e⟩

end Upq.Aq
