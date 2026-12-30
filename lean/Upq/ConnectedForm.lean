import Upq.Connected
import ClassicalFPP.RationalConnectedSesquilinearForm

/-! # Invariant Hermitian forms for a connected compact complexification -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
namespace Upq.Aq.ConnectedPair
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {M : GKCoordinates B g} [R : M.Presentation]

/-- Infinitesimal invariance suffices for the connected compact complexification. -/
def form (hc : ConnectedPair M) (γ : PairConjugation M) (Z : Representations.{0} M)
    (F : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (hs : F.IsSymm)
    (h : ∀ x v w, F (Z.action x v) w = F v (-(Z.action (γ.lie x) w))) :
    Z.InvariantHermitianForm γ where
  toForm := F
  hermitian := hs
  lieInvariant := h
  compactInvariant := by
    let := finiteTangent M
    apply sesquilinear_invariant_of_connected γ.coordinate R.separates hc Z.coaction F
    intro t v w
    have hd (s : AlgebraicGroupLieAlgebra ℂ B) (z : Z.V) :
        LinearMap.tensorComponent (tangentFunctional B s) (Z.coaction.coact z) =
          Z.action (M.inclusion s) z := (LinearMap.congr_fun (Z.differential s) z).symm
    rw [hd,hd,← γ.inclusion t]
    have he := h (γ.lie (M.inclusion t)) v w
    rw [γ.involutive,map_neg] at he
    exact eq_neg_iff_add_eq_zero.mp he

end Upq.Aq.ConnectedPair
end
