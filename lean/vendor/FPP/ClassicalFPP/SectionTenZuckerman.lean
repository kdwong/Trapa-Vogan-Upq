import ClassicalFPP.SectionTenComparison

/-! Comparison of the two Zuckerman functors at a central covering. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen

variable {K L K' L' g : Type} [Group K] [Group L] [Group K'] [Group L']
  [LieRing g] [LieAlgebra ℂ g] {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {H' : HarishChandraPair K' g} {J' : HarishChandraPair L' g}

/-- The compact Levi upstairs maps to the compact Levi downstairs.
Every element of the ambient kernel comes from the Levi kernel. -/
structure CoverSquare (r : J.CompactMap H) (s : J'.CompactMap H')
    (p : H'.CompactMap H) (q : J'.CompactMap J) : Prop where
  ambient : CentralQuotient p
  levi : CentralQuotient q
  commute (j : L') : p.hom (s.hom j) = r.hom (q.hom j)
  kernel (z : p.hom.ker) : ∃ y : q.hom.ker, s.hom y.val = z.val

namespace CoverSquare
variable {r : J.CompactMap H} {s : J'.CompactMap H'} {p : H'.CompactMap H}
  {q : J'.CompactMap J} (w : CoverSquare r s p q)

/-- Both restrictions are the original space with the same two actions. -/
def restriction (w : CoverSquare r s p q) :
    r.restrict ⋙ q.restrict ≅ p.restrict ⋙ s.restrict :=
  NatIso.ofComponents (fun X ↦ GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
    (fun j v ↦ by
      change X.compactAction (r.hom (q.hom j)) v = X.compactAction (p.hom (s.hom j)) v
      rw [w.commute]) (fun _ _ ↦ rfl)) (fun _ ↦ GK.hom_ext rfl)

include w in
theorem zuckerman_trivial (X : GK.{0} J) :
    TrivialOnKernel p (s.zuckerman.obj (q.restrict.obj X)) := by
  intro z
  obtain ⟨y, hy⟩ := w.kernel z
  let b := w.levi.central_action y
  let c := w.ambient.central_action z
  have he := c.zuckerman s b hy (q.restrict.obj X)
  have hf := (b.action_eq_id _).mpr (trivial_restrict q X y)
  apply (c.action_eq_id _).mp
  rw [← he, hf]
  exact s.zuckerman.map_id _

/-- Inflation commutes with the algebraic Zuckerman functor. -/
def zuckerman (w : CoverSquare r s p q) :
    r.zuckerman ⋙ p.restrict ≅ q.restrict ⋙ s.zuckerman :=
  right_comparison p.zuckermanAdjunction q.zuckermanAdjunction
    r.zuckermanAdjunction s.zuckermanAdjunction w.ambient.fullyFaithful
    w.levi.fullyFaithful w.restriction
    (fun X ↦ (w.ambient.image _).mpr (w.zuckerman_trivial X))

/-- The comparison in all cohomological degrees, with no hypothesis on
regularity or integrality of the infinitesimal character. -/
def derived (w : CoverSquare r s p q) (n : ℕ) :
    r.rightZuckerman n ⋙ p.restrict ≅ q.restrict ⋙ s.rightZuckerman n := by
  have := restriction_exact p
  have := restriction_exact q
  have := w.levi.injectives
  exact RightDerived.projectionIso r.zuckerman p.restrict q.restrict w.zuckerman n

end CoverSquare
end ClassicalFPP.SectionTen
