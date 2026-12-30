import Upq.Aq.Transitivity
import Upq.Aq.Coordinates
import Upq.Aq.LineEntries

/-! # Constructing the nested parabolics for a consecutive group of columns -/

noncomputable section
open CategoryTheory ClassicalFPP
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q r s : ℕ} {G : UnitaryPair p q} {H : UnitaryPair r s}

theorem Admissible.shift {I : Columns} (h : Admissible I) (a : ℤ) : Admissible (Aq.shift a I) := by
  rw [Admissible,Aq.shift,List.pairwise_map]
  apply List.Pairwise.imp _ h
  intro x y hxy
  simp only [Column.center,Column.high,Column.shift,Column.size] at hxy ⊢
  omega

open Nest

theorem Nest.Segment.stages (T : Segment p q) (G : UnitaryPair p q) (H : UnitaryPair r s)
    (hc : Signature T.coarse r s) (ha : Admissible T.inner) (Y : Representations.{0} H.pair) :
    Induces H T.fine Y ↔
      ∃ X, Induces G T.inner X ∧ Insertion T.pre T.post T.pos G H X Y := by
  constructor
  · rintro ⟨P,Z,hz,⟨e⟩⟩
    obtain ⟨O,u,L,h⟩ := Segment.align P.layout hc
    obtain ⟨_,_,_,⟨Q⟩⟩ := O.exists_realized H
    obtain ⟨_,_,_,⟨R⟩⟩ := L.exists_realized G
    let X := (R.parabolic.N.rightInductionFunctor G.algebraic.preservesBracket R.parabolic.N.degree).obj R.line
    have hv := u.product_spec G Q X
    have hc' := (External.trapa R.parabolic R.line T.inner_sig (admissible_iff_mediocre.mp ha) R.character).1
    have hd : Compatible P Q.parabolic R.parabolic u :=
      Segment.Agrees.compatible (P := P) (Q := Q.parabolic) (R := R.parabolic) h
    obtain ⟨j⟩ := External.inductionInStages hd hz R.character hc' ⟨Iso.refl _⟩ hv
    exact ⟨X,R.induces,Q.parabolic,_,⟨u,hv⟩,⟨e ≪≫ j⟩⟩
  rintro ⟨X,⟨R,W,hw,he⟩,Q,V,⟨u,hv⟩,⟨e⟩⟩
  change Parabolic H T.coarse at Q
  change Within Q.layout T.mid p q at u
  obtain ⟨F,h⟩ := Segment.refine_layout u R.layout
  obtain ⟨_,_,_,⟨P⟩⟩ := F.exists_realized H
  have hd : Compatible P.parabolic Q R u :=
    Segment.Agrees.compatible (P := P.parabolic) (Q := Q) (R := R) h
  have hc' := (External.trapa R W T.inner_sig (admissible_iff_mediocre.mp ha) hw).1
  obtain ⟨j⟩ := External.inductionInStages hd P.character hw hc' he hv
  exact ⟨P.parabolic,P.line,P.character,⟨e ≪≫ j.symm⟩⟩

theorem consecutive (H : UnitaryPair r s) (G : UnitaryPair p q) (U V : Columns)
    (hn : 0 < p+q) (hu : upper U + p + upper V = r) (hv : lower U + q + lower V = s)
    {I : Columns} (hi : Signature I p q) (ha : Admissible I) (Y : Representations.{0} H.pair) :
    Induces H (U ++ I ++ V) Y ↔
      ∃ X, Induces G (shift (-(rank V:ℤ)) I) X ∧ Insertion U V hn G H X Y := by
  let T : Segment p q := ⟨U,I,V,hi,hn⟩
  exact T.stages G H (T.coarse_sig hu hv) (ha.shift _) Y

end Upq.Aq
