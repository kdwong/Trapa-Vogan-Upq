import Upq.Aq.HighestCochain

/-! # The special case of a compact Levi character -/

noncomputable section
open ClassicalFPP

section
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q}

open CategoryTheory Rows LieCochain
namespace Parabolic
variable (P : Parabolic G J)
local notation "𝔨" => compactLie G
local notation "𝔥" => P.compactLevi
set_option quotPrecheck false
local notation "𝔳" => (𝔨 ⧸ (𝔥).toSubmodule)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem in_one_degree (V : Representations.{0} P.N.ambientPair)
    (T : Representations.{0} (Rows.pair G)) [FiniteDimensional ℂ T.V]
    (n : ℕ) (a : ⋀[ℂ]^n (𝔳)) (u : T.V) (v : V.V)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ x : P.compactLevi, ∃ z w : ℂ, relativeExteriorAction P.compactLevi n x a = z • a ∧
      T.action x.val u = w • u ∧ V.action x.val.val v = (z+w) • v)
    (hz : ∀ j, CompactRelative.Admits P.compactAtLevi P.compactLevi
      (Representations.restrictCompact P.compactRestriction T) (P.N.stage.restrictAmbientToCompact.obj V) j → j = n) :
    Nontrivial (T ⟶ G.pair.compactRestrictionFunctor.obj ((P.N.stage.derived n).obj V)) := by
  refine P.in_highest_degree V T n a u v ha hu hv (H := 0) (R := fun _ ↦ True) trivial ?_
    (fun x _ ↦ h x) hz
  exact fun S h _ ↦ top_unique (fun x _ ↦ h x trivial)

end Parabolic
end Upq.Aq
end

end
