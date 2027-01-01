import AlgebraicFPP.InductionStageIsolatedMultiplicity
import Upq.Aq.CompactCochain
import ClassicalFPP.RationalComoduleExact
import Upq.Aq.RationalHighest
import Upq.Aq.Descend

/-! # A compact type supported on one term of the relative complex -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule

section
/-! ## A criterion for occurrence in a normalized derived functor -/

open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}


open CategoryTheory Rows LieCochain
namespace Parabolic
variable (P : Parabolic G J)
local notation "𝔨" => compactLie G
local notation "𝔥" => P.compactLevi
set_option quotPrecheck false
local notation "𝔳" => (𝔨 ⧸ (𝔥).toSubmodule)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem in_highest_degree (V : Representations.{0} P.N.ambientPair)
    (T : Representations.{0} (Rows.pair G)) [FiniteDimensional ℂ T.V]
    (n : ℕ) (a : ⋀[ℂ]^n (𝔳)) (u : T.V) (v : V.V)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    {H : P.compactLevi} {R : P.compactLevi → Prop} (hp : R H) (hs : Highest.Spanning H R)
    (h : ∀ x : P.compactLevi, R x → ∃ z w : ℂ, relativeExteriorAction P.compactLevi n x a = z • a ∧
      T.action x.val u = w • u ∧ V.action x.val.val v = (z+w) • v)
    (hz : ∀ j, CompactRelative.Admits P.compactAtLevi P.compactLevi
      (Representations.restrictCompact P.compactRestriction T) (P.N.stage.restrictAmbientToCompact.obj V) j → j = n) :
    Nontrivial (T ⟶ G.pair.compactRestrictionFunctor.obj ((P.N.stage.derived n).obj V)) := by
  let := RowProjection.finite P
  refine (nontrivial_iff_exists_ne 0).mpr (P.N.stage.isolated_multiplicity V n T ?_ ?_)
  · intro j hj f
    exact Classical.byContradiction fun hf ↦ hj (hz j (CompactRelative.admits_of_hom (G := G) P.N.stage T V j ⟨f,0,hf⟩))
  let E := ⋀[ℂ]^n P.N.stage.compactDirections
  let := P.N.stage.exteriorCompact n
  let := corestrictRationalComodule P.N.compact.coordinate.toCoalgHom T.coaction
  let := tensor ℂ P.B E T.V
  let : TauCeti.Comodule ℂ P.B V.V := V.coaction
  apply (nontrivial_iff_exists_ne 0).mp
  change Nontrivial (Hom ℂ P.B (E ⊗[ℂ] T.V) V.V)
  let e := LieEquiv.ofBijective P.compactLeviPair.inclusion
    ⟨(P.compactLeviPresentation).injective,P.compactLevi_full⟩
  refine Highest.rational (U := E ⊗[ℂ] T.V) (V := V.V)
    P.leviPresentation.separates P.leviPresentation.linearReductivity
    P.realized.connected e hp hs (u := a ⊗ₜ[ℂ] u) (v := v) (fun h₀ ↦ hu
      (Langlands.RealCoveringGroups.complex_tmul_left_injective ha
        (h₀.trans (map_zero (TensorProduct.mk ℂ E T.V a)).symm))) hv ?_
  intro D hD
  obtain ⟨z,w,hz',hw,he⟩ := h (P.compactLeviPair.inclusion D) hD
  refine ⟨z+w,?_,?_⟩
  · change coactComponent (tangentFunctional P.B D) _ = _
    change T.action (P.N.stage.compactTangent D) u = _ at hw
    refine (CompactRelative.cochain_action (G := G) P.N.stage T n D a u).trans ?_
    change relativeExteriorAction P.N.stage.compactLeviImage n
      (P.N.stage.restrictedCompactPair.inclusion.rangeRestrict D) a = z • a at hz'
    rw [hz',hw,add_smul]
    exact congrArg₂ (· + ·) (TensorProduct.smul_tmul' z a u).symm
      (TensorProduct.tmul_smul w a u)
  change coactComponent (tangentFunctional P.B D) _ = _
  rw [← V.differential]
  change V.action (P.N.stage.ambientPair.inclusion D) v = _
  rw [← P.N.stage.compactTangent_val]
  exact he

end Parabolic
end Upq.Aq
end

end
