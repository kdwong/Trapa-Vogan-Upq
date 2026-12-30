import Upq.Aq.LowerEnlargement
import Upq.Aq.FramePairing
import Upq.Aq.Stages
import Upq.Aq.ExteriorProduct
import Upq.Aq.MiddleGood

/-! # The good range theorem and the compact pairing in Section 30 -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq

variable {p q : ℕ} {G : UnitaryPair p q} {H : UnitaryPair p (q+2*p)}
  {X : Representations.{0} G.pair} {Y : Representations.{0} H.pair}
  {M : ℤ} {L : Multiset ℤ}

namespace External

/-- The good range theorem for a θ-stable parabolic with arbitrary
irreducible Harish–Chandra coefficients of real integral character. -/
axiom good_range {J : Columns} (P : Parabolic G J) (Z : Representations.{0} P.pair)
    (ht : P.ThetaStable) (hc : Z.IsHarishChandra) (hi : Z.IsIrreducible)
    (hg : P.GoodRange Z)
    (he : Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z)) :
    Concentrated P Z ∧ X.IsHarishChandra ∧ X.IsIrreducible ∧
      (Z.IsUnitarizable P.conjugation →
        ((P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z).IsUnitarizable
          G.context.conjugation)

end External

theorem LowerExtension.good_range (he : LowerExtension G H M X Y)
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hs : Spectrum G X L) (hg : Good p q M L) :
    Y.IsHarishChandra ∧ Y.IsIrreducible ∧
      (X.IsUnitarizable G.context.conjugation → Y.IsUnitarizable H.context.conjugation) ∧
      Cauchy.Pairing G X H Y (M+p) := by
  obtain ⟨_,P,Z,hp,⟨e⟩⟩ := he
  obtain ⟨C⟩ := Relative.product_coordinates hp
  obtain ⟨hz,hy,hiy,huy⟩ := External.good_range P Z P.theta_stable (C.harishChandra hc hi)
    (C.irreducible hi) (C.goodRange hs hg) ⟨e⟩
  exact ⟨hy,hiy,fun h ↦ (Representations.isUnitarizable_iff_of_iso H.context.conjugation e).mpr
    (huy (Relative.ProductCoordinates.product_unitary hp h)),
    Rectangles.Frame.pairing hc hy hp hz ⟨e⟩⟩

theorem LowerExtension.spectrum (he : LowerExtension G H M X Y) (h : Spectrum G X L) :
    Spectrum H Y (enlarged (p+q) p M L) := by
  obtain ⟨_,he⟩ := he
  simpa only [zero_add] using he.spectrum h

theorem extend_lower (G : UnitaryPair p q) (H : UnitaryPair p (q+2*p))
    (hp : 0 < p) (M : ℤ) (X : Representations.{0} G.pair) : ∃ Y, LowerExtension G H M X Y := by
  obtain ⟨Y,h⟩ := extension_exists (m := 0) (n := p) M (by omega) (by omega) G H X
  exact ⟨Y,hp,h⟩

end Upq.Aq
