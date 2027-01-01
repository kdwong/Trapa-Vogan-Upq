import Upq.Aq.ThetaPrincipal
import Upq.Aq.FilteredEuler
import Upq.Aq.PositiveSystems

/-! # The cohomological induction functor on the principal series -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.Vogan.Data
open Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 850000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q n : ℕ} {G : UnitaryPair p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  {D : Data p q} {c : Chamber} {X Y : Representations.{0} G.pair}
  (Q : G.coords.BlockInductionCoordinates D.layout B H)

local notation "I" => stage (G := G) Q

theorem to_functor (hY : D.seriesAt c n Q Y) :
    ∃ Z, D.Principal c Q Z ∧ Nonempty (Y ≅ Pf.rightCohomology (normalized Q) Z n) := by
  obtain ⟨W,M,Z,e,U,N,hw,hm,hz,hu,hn,hy⟩ := hY
  let V := (inflater Q).obj Z
  obtain ⟨b⟩ := inflation_iso Q Z hu
  obtain ⟨t⟩ := IsCoinduced.nonempty_iso hn ((I).isCoinduced V) b.symm
  obtain ⟨a⟩ := isDerivedZuckerman_nonempty_iso G.algebraic.preservesBracket
    Q.ambientPairPresentation.preservesBracket _ hy
  exact ⟨Z,⟨W,M,e,hw,hm,hz⟩,⟨a ≪≫ ((I).derived n).mapIso t⟩⟩

theorem from_functor {Z : Representations.{0} Q.leviPair} (h : D.Principal c Q Z) (n : ℕ) :
    ∃ Y, D.seriesAt c n Q Y ∧ Nonempty (Y ≅ Pf.rightCohomology (normalized Q) Z n) := by
  let U := (inflater Q).obj Z
  let N := (I).coinduction.obj U
  let hQ := Q.ambientPairPresentation.preservesBracket
  obtain ⟨Y,hy⟩ := exists_derived_of_resolution (P := G.pair) (Q := Q.ambientPair) (M := N)
    G.algebraic.preservesBracket Q.restriction.toCoalgHom.toLinearMap
      (algebraicInjectiveResolution hQ N) n
  obtain ⟨W,M,e,hw,hm,hz⟩ := h
  exact ⟨Y,⟨W,M,Z,e,U,N,hw,hm,hz,inflation Q Z,(I).isCoinduced U,hy⟩,
    isDerivedZuckerman_nonempty_iso G.algebraic.preservesBracket hQ _ hy⟩

theorem constituent_iff :
    (∃ Y, D.seriesAt c n Q Y ∧ X.IsSubquotient Y) ↔
    ∃ Z, D.Principal c Q Z ∧ X.IsSubquotient (Pf.rightCohomology (normalized Q) Z n) := by
  constructor
  · rintro ⟨Y,hy,hx⟩
    obtain ⟨Z,hz,⟨e⟩⟩ := to_functor Q hy
    exact ⟨Z,hz,subquotient_of_iso e hx⟩
  rintro ⟨Z,hz,hx⟩
  obtain ⟨Y,hy,⟨e⟩⟩ := from_functor Q hz n
  exact ⟨Y,hy,subquotient_of_iso e.symm hx⟩

end Upq.Aq.Vogan.Data
end
