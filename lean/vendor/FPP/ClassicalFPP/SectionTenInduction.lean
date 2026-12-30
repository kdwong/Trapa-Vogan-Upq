import SharedGK.Modules.Basic
import ClassicalFPP.SectionTenKernel
import ClassicalFPP.SectionTenAdditive
import ClassicalFPP.RationalPoints

/-! The central kernel acts compatibly with normalized right cohomological induction. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.RealCoveringGroups.HarishChandraPair
namespace ClassicalFPP.SectionTen.Central
open RationalComodule
variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {U V : LieSubalgebra ℂ g} {h : J.Stable U} {l : J.Stable V}
  {y : L} (b : Central J y) (p : h.Projection l)

include b in
theorem determinant_trivial :
    l.pair.group.point y (GKCoordinates.determinantCoefficient p.radical.coaction) = 1 := by
  have he : atPoint (l.pair.group.point y) p.radical.coaction = LinearMap.id := by
    apply LinearMap.ext
    intro v
    rw [p.radical_evaluation]
    apply p.radicalInclusion_injective
    rw [p.radicalInclusion_compact]
    exact (b.on_subalgebra h).trivial _
  exact (det_atPoint (l.pair.group.point y) p.radical.coaction).symm.trans
    (by rw [he, LinearMap.det_id])

theorem normalized (X : GK.{0} l.pair) :
    p.normalizedCoinduction.map ((b.on_subalgebra l).action.app X) =
      b.action.app (p.normalizedCoinduction.obj X) := by
  have he : p.normalizedInflation.map ((b.on_subalgebra l).action.app X) =
      (b.on_subalgebra h).action.app (p.normalizedInflation.obj X) := by
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    change X.compactAction y v = (p.normalizedInflation.obj X).compactAction y v
    refine Eq.trans ?_ (p.normalizedInflation_compactAction X y v).symm
    rw [b.determinant_trivial p, one_smul]
  rw [Stable.Projection.normalizedCoinduction, Functor.comp_map, he]
  exact b.coinduction h _

variable {z : K} (c : Central H z) (r : J.CompactMap H)

/-- Equality of the central actions in each cohomological degree. -/
theorem induction (e : r.hom y = z) (n : ℕ) (X : GK.{0} l.pair) :
    (r.rightCohomologicalInduction p n).map ((b.on_subalgebra l).action.app X) =
      c.action.app ((r.rightCohomologicalInduction p n).obj X) := by
  rw [CompactMap.rightCohomologicalInduction, Functor.comp_map, b.normalized]
  exact c.derived r b e n _

include b c in
/-- A simple inducing module is trivial on the kernel if and only if its
nonzero induced object is trivial there. -/
theorem induction_trivial_iff (e : r.hom y = z) (n : ℕ) (X : GK.{0} l.pair) [Simple X]
    (hne : 𝟙 ((r.rightCohomologicalInduction p n).obj X) ≠ 0) :
    (∀ v, ((r.rightCohomologicalInduction p n).obj X).compactAction z v = v) ↔
    (∀ v, X.compactAction y v = v) := by
  have : p.normalizedInflation.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  have : (r.rightZuckerman n).Additive := derived_additive r.zuckerman n
  have : (r.rightCohomologicalInduction p n).Additive := by
    unfold CompactMap.rightCohomologicalInduction Stable.Projection.normalizedCoinduction
    infer_instance
  rw [← c.action_eq_id, ← (b.on_subalgebra l).action_eq_id, ← b.induction p c r e n X]
  constructor
  · intro hx
    exact faithful_on_simple (r.rightCohomologicalInduction p n) hne _ _
      (hx.trans ((r.rightCohomologicalInduction p n).map_id X).symm)
  intro hx
  rw [hx]
  exact (r.rightCohomologicalInduction p n).map_id X

end ClassicalFPP.SectionTen.Central
