import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedModule

/-! The scalar action on a one-dimensional inducing line. -/

noncomputable section
open Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

theorem induced_generator_action
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] (b : LieSubalgebra ℂ g)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (X : b) :
    UniversalEnvelopingAlgebra.ι ℂ (X : g) • compactLieInducedGenerator b d 1 =
      d X 1 • compactLieInducedGenerator b d 1 := by
  have he := compactLieInducedGenerator_intertwines b d X (1 : ℂ)
  exact he.trans (by simpa only [smul_eq_mul, mul_one] using
    (compactLieInducedGenerator b d).map_smul (d X 1) (1 : ℂ))

end ClassicalFPP.SectionFive
