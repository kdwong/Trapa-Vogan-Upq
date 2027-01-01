import Upq.Aq.StageBound
import Upq.Aq.ThetaFunctor
import Upq.Aq.SeriesSupport
import Upq.Aq.BottomDegree

/-! # Opposite real chambers at a prescribed lowest type -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory Upq.Aq.BlockInduction
open scoped Classical TensorProduct
namespace Upq.Aq
open Vogan
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 3000
variable {p q n : ℕ} {G : UnitaryPair p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  {D : Data p q} {c : Chamber} {X Y : Representations.{0} G.pair}
  (Q : G.coords.BlockInductionCoordinates D.layout B H)

/-- Vogan, Theorem 4.1.4, on the principal series of the Levi alone.
Reflection in each split plane negates the real differential and fixes
the character of the paired circle. -/
axiom External.principalComparison (h : D.Standard) {Z : Representations.{0} Q.leviPair}
    (hz : D.Principal c Q Z) (b : Chamber) :
    ∃ (T : Representations.{0} Q.leviPair) (M : Multiset (Pf.IrreducibleHC Q.leviPair)),
      D.Principal b Q T ∧ Pf.Composition Q.leviPair Z M ∧ Pf.Composition Q.leviPair T M

/-- Vogan, Lemma 6.3.33(b). Cohomological induction of a simple
Harish-Chandra module from a θ-stable parabolic has finite length. -/
axiom External.finiteCohomology {d : UnitaryBlockDatum p q}
    (R : G.coords.BlockInductionCoordinates d B H) (T : Pf.IrreducibleHC R.leviPair) (j : ℕ) :
    ∃ A, Pf.Series G (Pf.rightCohomology (normalized R) T.val j) A

namespace Vogan.Data

local notation "I" => stage (G := G) Q

theorem euler (T : Pf.IrreducibleHC Q.leviPair) :
    ∃ A, Pf.EulerClass G (Pf.rightCohomology (normalized Q) T.val) D.degree A := by
  choose W hW using External.finiteCohomology Q T
  let r := Module.finrank ℂ (Rows.compactLie G ⧸ (I).compactLeviImage.toSubmodule)
  refine ⟨_,max D.degree r,le_max_left _ _,W,hW,fun j hj ↦ ?_,rfl⟩
  exact CompactRelative.vanishing (G := G) (I) (U := (inflater Q).obj T.val)
    (j := j) (Iso.refl _) ((le_max_right _ r).trans_lt hj)

theorem prescribed (h : D.Standard) {μ : Dominant p q} (hw : μ.val = D.weight)
    (ho : G.Occurs X μ) {Z : Representations.{0} Q.leviPair} (hz : D.Principal c Q Z)
    (j : ℕ) (hs : X.IsSubquotient (Pf.rightCohomology (normalized Q) Z j)) : j = D.degree := by
  obtain ⟨U,i,f,hi,hf⟩ := hs
  have hocc := occurrence (morphism_intertwines i) (morphism_intertwines f) hi hf ho
  exact middle (G := G) (d := D.datum) (D.place false true Q) (n := j)
    h.valid (hw.trans h.weight_eq.symm) hocc (Principal.scalar Q hz _)
    (inflation Q Z) (Iso.refl _)

/-- Equality in the Grothendieck group of the Levi gives equality
of Euler characteristics. For a simple module carrying the prescribed
type, only the middle degree can contribute. -/
theorem change (h : D.Standard) (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    {μ : Dominant p q} (hw : μ.val = D.weight) (ho : G.Occurs X μ)
    (hs : ∃ Y, D.Series G c D.degree Y ∧ X.IsSubquotient Y) (b : Chamber) :
    ∃ Y, D.Series G b D.degree Y ∧ X.IsSubquotient Y := by
  obtain ⟨Y,⟨B,H,hB,hH,u,v,R,hY⟩,hx⟩ := hs
  obtain ⟨Z,hz,hx⟩ := (constituent_iff R).mp ⟨Y,hY,hx⟩
  obtain ⟨T,M,ht,h₁,h₂⟩ := External.principalComparison R h hz b
  choose W hW using euler R
  let V : Pf.SimpleObject G := ⟨X,hc,hi⟩
  have he := ((h₁.euler (normalized R) W hW).subquotient_iff V (prescribed R h hw ho hz)).mp hx
  have hh := ((h₂.euler (normalized R) W hW).subquotient_iff V (prescribed R h hw ho ht)).mpr he
  obtain ⟨N,hn,hs⟩ := (constituent_iff R).mpr ⟨T,ht,hh⟩
  exact ⟨N,⟨B,H,hB,hH,u,v,R,hn⟩,hs⟩

end Vogan.Data
end Upq.Aq
end
