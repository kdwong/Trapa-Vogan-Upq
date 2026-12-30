import ClassicalFPP.ExteriorLieAction
import ClassicalFPP.MixedLieCochainAction
import ClassicalFPP.MixedLieCochainDifferential

noncomputable section

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {W N V : Type*} [LieRing W] [LieAlgebra ℂ W] [LieRing N] [LieAlgebra ℂ N]
  [AddCommGroup V] [Module ℂ V]
  (L : LieSubalgebra ℂ W) (t : N →ₗ⁅ℂ⁆ L) (ρ : W →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "T" => W ⧸ L.toSubmodule
local notation "i" => L.incl.comp t

/-- The coefficient of a fixed transverse degree is the space of
homomorphisms from the corresponding exterior power of the quotient. -/
def mixedQuotientCochainAction (c : ℕ) :
    N →ₗ⁅ℂ⁆ Module.End ℂ ((⋀[ℂ]^c T) →ₗ[ℂ] V) :=
  letI := LieRingModule.compLieHom V (ρ.comp i)
  letI := LieModule.compLieHom V (ρ.comp i)
  letI := LieRingModule.compLieHom (⋀[ℂ]^c T) ((relativeExteriorAction L c).comp t)
  letI := LieModule.compLieHom (⋀[ℂ]^c T) ((relativeExteriorAction L c).comp t)
  LieModule.toEnd ℂ N ((⋀[ℂ]^c T) →ₗ[ℂ] V)

theorem mixedQuotientCochainAction_apply (c : ℕ) (x : N) :
    mixedQuotientCochainAction L t ρ c x =
      exteriorHomAction (ρ (i x)) (quotientAdjointLieHom L (t x)) c := rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projected coboundary on the mixed restriction is the ordinary
Chevalley–Eilenberg coboundary with the exterior-power coefficient action. -/
theorem mixedCochainRestriction_quotient_differential (j : T →ₗ[ℂ] W)
    (hj : ∀ y, L.toSubmodule.mkQ (j y) = y)
    (a c : ℕ) (f : Cochain W V (a + c))
    (hf : f ∈ transverseCochainFiltration L.toSubmodule (a + c) c) :
    mixedCochainRestriction (i).toLinearMap j (a + 1) c
      ((differential ρ.toLinearMap (LieAlgebra.ad ℂ W).toLinearMap (a + c) f).domDomCongr
        (finCongr (Nat.add_right_comm a 1 c).symm)) =
      differential (mixedQuotientCochainAction L t ρ c).toLinearMap
        (LieAlgebra.ad ℂ N).toLinearMap a (mixedCochainRestriction (i).toLinearMap j a c f) := by
  refine mixedCochainRestriction_differential (i).toLinearMap j L.toSubmodule
    (fun x ↦ (t x).property) c ρ.toLinearMap (LieAlgebra.ad ℂ W).toLinearMap
    (mixedQuotientCochainAction L t ρ c).toLinearMap (LieAlgebra.ad ℂ N).toLinearMap
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm) ?_ a f hf
  intro r x u hu
  change mixedCochainRestriction (i).toLinearMap j r c
    (cochainAction (ρ (i x)) (LieAlgebra.ad ℂ W (i x)) (r + c) u) =
      cochainAction (mixedQuotientCochainAction L t ρ c x) (LieAlgebra.ad ℂ N x) r
        (mixedCochainRestriction (i).toLinearMap j r c u)
  rw [mixedQuotientCochainAction_apply]
  exact mixedCochainRestriction_quotient_cochainAction L.toSubmodule (i).toLinearMap j
    (fun z ↦ (t z).property) hj (ρ (i x)) (LieAlgebra.ad ℂ W (i x)) (LieAlgebra.ad ℂ N x)
    (quotientAdjointLieHom L (t x)) (fun z ↦ (i).map_lie x z) (fun _ ↦ rfl) r c hu

end ClassicalFPP.LieCochain
