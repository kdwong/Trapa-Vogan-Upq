import Upq.Aq.Induction

/-! # Cohomological induction with two exterior compact factors -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {p q m n : ℕ}

/-- The same exterior size on each side, with characters det^e and
det^(-e). In the middle the exponent in the coordinate formula is zero. -/
def frame (p q m n : ℕ) (e : ℤ) (hn : 0 < p+q) (ha : 0 < m+n) : Columns :=
  [⟨m,n,e + ↑(p+q+(m+n)),ha⟩, ⟨p,q,(m+n:ℕ),hn⟩, ⟨m,n,-e,ha⟩]

variable (e : ℤ) (hn : 0 < p+q) (ha : 0 < m+n)

theorem frame_exponents :
    let J := frame p q m n e hn ha
    exponent J ⟨0,by simp [J,frame]⟩ = e ∧
    exponent J ⟨1,by simp [J,frame]⟩ = 0 ∧
    exponent J ⟨2,by simp [J,frame]⟩ = -e := by
  simp [frame,exponent,Column.size]

namespace Nest
variable {J : Columns} {r s : ℕ}

/-- A bijection onto exactly the coordinates of one block. -/
structure Within (d : Layout J r s) (k : Fin J.length) (p q : ℕ) where
  idx : Fin (p+q) ↪ Fin (r+s)
  rows : ∀ i, (idx i).val < r ↔ i.val < p
  range : ∀ j, j ∈ Set.range idx ↔ d.block j = k

namespace Within

def Product (G : UnitaryPair p q) {H : UnitaryPair r s} (Q : Parabolic H J) {k : Fin J.length}
    (a : Within Q.layout k p q)
    (X : Representations.{0} G.pair) (Z : Representations.{0} Q.pair) : Prop :=
  ∃ f : X.V ≃ₗ[ℂ] Z.V,
    (∀ x v, Z.action x (f v) =
      f (X.action (G.coords.lie.symm ((H.coords.lie (x : H.g)).submatrix a.idx a.idx)) v) +
      Q.layout.traces (H.coords.lie (x : H.g)) • f v) ∧
    ∀ k : Q.B →ₐ[ℂ] ℂ,
      let h := H.coords.compactCoordinateMatrix.map (fun z ↦ k (Q.N.compact.coordinate z))
      ∃ g : _ →ₐ[ℂ] ℂ, G.coords.compactCoordinateMatrix.map g = h.submatrix a.idx a.idx ∧
        ∀ v, RationalComodule.atPoint k Z.coaction (f v) =
          Q.layout.determinants h • f (RationalComodule.atPoint g X.coaction v)

end Within
end Nest

abbrev Middle.mid (e : ℤ) (hn : 0 < p+q) (ha : 0 < m+n) : Fin (frame p q m n e hn ha).length :=
  ⟨1,by simp [frame]⟩

/-- Coordinates of the central block of a three-block parabolic. -/
abbrev Middle {p' q' : ℕ} (d : Layout (frame p q m n e hn ha) p' q') :=
  Nest.Within d (Middle.mid e hn ha) p q

/-- The external product of X with the two determinant lines. On the
middle factor the Lie action and the rational compact action are the
prescribed actions on X. -/
def Product {p' q' : ℕ} (G : UnitaryPair p q) (H : UnitaryPair p' q')
    (P : Parabolic H (frame p q m n e hn ha))
    (X : Representations.{0} G.pair) (Z : Representations.{0} P.pair) : Prop :=
  ∃ s : Middle e hn ha P.layout, Nest.Within.Product G P s X Z

/-- Induction in the compact middle degree, without a range condition. -/
def ExtendsBy {p' q' : ℕ} (G : UnitaryPair p q) (H : UnitaryPair p' q')
    (X : Representations.{0} G.pair) (Y : Representations.{0} H.pair) : Prop :=
  ∃ (P : Parabolic H (frame p q m n e hn ha)) (Z : Representations.{0} P.pair),
    Product e hn ha G H P X Z ∧ Nonempty (Y ≅ (P.N.rightInductionFunctor H.algebraic.preservesBracket P.N.degree).obj Z)

end
variable {p q : ℕ}

/-- The lower extension J_M of Section 30, with a = p. -/
def LowerExtension (G : UnitaryPair p q) (H : UnitaryPair p (q+2*p)) (M : ℤ)
    (X : Representations.{0} G.pair) (Y : Representations.{0} H.pair) : Prop :=
  ∃ hp : 0 < p, ExtendsBy (m := 0) (n := p) M (show 0 < p+q by omega)
    (show 0 < 0+p by omega) G H X Y

end Upq.Aq
