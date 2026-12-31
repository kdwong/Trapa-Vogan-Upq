import Upq.Aq.LeviConjugacy
import Upq.Aq.EulerFinite
import Upq.Aq.LeviPermutation

/-! # Invariance of Euler induction under compact conjugacy -/

noncomputable section
open ClassicalFPP CategoryTheory Equiv
open scoped Classical
namespace Upq.Aq.Pf.Matching
open Representations WeylTensor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {I J : Columns} {G : UnitaryPair p q}
  {P : Parabolic G I} {Q : Parabolic G J} (d : Matching P Q)
set_option backward.isDefEq.respectTransparency false

theorem coinduced (X : Representations.{0} P.pair) :
    IsCoinduced Q.N.parabolic.incl (Q.N.normalizedInflationFunctor.obj (d.transfer X))
      (d.ambient.obj (P.N.normalizedCoinductionFunctor.obj X)) := by
  let M := P.N.normalizedCoinductionFunctor.obj X
  let U := P.N.normalizedInflationFunctor.obj X
  have h : IsCoinduced P.N.parabolic.incl U M := P.N.stage.isCoinduced U
  obtain ⟨e,he,H⟩ := h
  refine ⟨e,restrict_intertwines _ ?_,?_⟩
  · intro x u
    exact (he.1 (d.parabolic x) u).trans (d.inflated X x (e u)).symm
  intro Y f hf
  have h : IntertwinesRestriction P.N.parabolic.incl LinearMap.id (d.symm.ambient.obj Y) U f := by
    apply restrict_intertwines
    intro x u
    have hh : d.parabolic (d.symm.parabolic x) = x := Subtype.ext (d.reverse x.val)
    exact (hf.1 (d.symm.parabolic x) u).trans
      ((d.inflated X (d.symm.parabolic x) (f u)).trans (by rw [hh]; rfl))
  obtain ⟨F,⟨hF,hfe⟩,hu⟩ := H _ _ h
  refine ⟨F,⟨?_,hfe⟩,?_⟩
  · apply (show ConnectedPair Q.N.ambientPair from Q.realized.connected).intertwines
    intro x u
    have ht := hF.1 (d.change x) u
    change F (Y.action (d.symm.change (d.change x)) u) = _ at ht
    rw [d.invert] at ht
    exact ht
  rintro g ⟨hg,hge⟩
  refine hu g ⟨?_,hge⟩
  apply (show ConnectedPair P.N.ambientPair from P.realized.connected).intertwines
  intro x u
  have ht := hg.1 (d.symm.change x) u
  change _ = M.action (d.change (d.symm.change x)) (g u) at ht
  rw [d.reverse] at ht
  exact ht

theorem induced (X : Representations.{0} P.pair) (j : ℕ) :
    Nonempty (((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj X) ≅
      ((Q.N.rightInductionFunctor G.algebraic.preservesBracket j).obj (d.transfer X))) := by
  obtain ⟨e⟩ := (d.coinduced X).nonempty_iso
    (Q.N.stage.isCoinduced (Q.N.normalizedInflationFunctor.obj (d.transfer X))) (Iso.refl _)
  exact ⟨(d.derivedIso j).app (P.N.normalizedCoinductionFunctor.obj X) ≪≫ (derived Q j).mapIso e⟩

theorem euler (X : Representations.{0} P.pair) {A} (h : HasEuler P X A) :
    HasEuler Q (d.transfer X) A := by
  let e (j : ℕ) := Classical.choice (d.induced X j)
  obtain ⟨n,hn,W,hW,hw,he⟩ := h
  unfold HasEuler
  rw [← d.degree]
  refine ⟨n,hn,W,fun j ↦ (hW j).of_iso (e j).symm,?_,he⟩
  intro j hj
  have := hw j hj
  exact (injective_of_mono (e j).inv).subsingleton

end Upq.Aq.Pf.Matching
end
