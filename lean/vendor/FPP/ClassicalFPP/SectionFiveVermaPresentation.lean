import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveVermaRelations
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The root-relation quotient is the restriction of the corresponding actual Verma quotient. -/

noncomputable section
open Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

theorem exists_pbw_relation_quotient_equiv
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
    (k p : LieSubalgebra ℂ g) (hc : IsCompl p.toSubmodule k.toSubmodule)
    (d : k →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (E : UniversalEnvelopingAlgebra ℂ p ≃ₗ[ℂ] compactLieInducedModule k d)
    (hE : ∀ u, E u = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl u • compactLieInducedGenerator k d 1)
    {S : Type*} (rel : S → UniversalEnvelopingAlgebra ℂ p)
    (hw : ∀ s (X : k), ∃ c : ℂ, UniversalEnvelopingAlgebra.ι ℂ (X : g) • E (rel s) = c • E (rel s)) :
    let J := Submodule.span (UniversalEnvelopingAlgebra ℂ p) (Set.range rel)
    let N := Submodule.span (UniversalEnvelopingAlgebra ℂ g) (Set.range fun s ↦ E (rel s))
    ∃ q : (UniversalEnvelopingAlgebra ℂ p ⧸ J) ≃ₗ[ℂ] (compactLieInducedModule k d ⧸ N),
      (∀ u, q (J.mkQ u) = N.mkQ (E u)) ∧
      ∀ a x, q (a • x) = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl a • q x := by
  intro J N
  let q : (UniversalEnvelopingAlgebra ℂ p ⧸ J) ≃ₗ[ℂ] (compactLieInducedModule k d ⧸ N) :=
    Submodule.Quotient.equiv (J.restrictScalars ℂ) (N.restrictScalars ℂ) E
      (pbw_relation_span k p hc d E hE rel hw)
  have hq (u : UniversalEnvelopingAlgebra ℂ p) : q (J.mkQ u) = N.mkQ (E u) := rfl
  refine ⟨q, hq, fun a x ↦ ?_⟩
  obtain ⟨u, rfl⟩ := J.mkQ_surjective x
  calc
    q (a • J.mkQ u) = q (J.mkQ (a * u)) := congrArg q (J.mkQ.map_smul a u).symm
    _ = N.mkQ (E (a * u)) := hq _
    _ = N.mkQ (TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl a • E u) :=
      congrArg N.mkQ (by simp only [hE, map_mul, mul_smul])
    _ = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl a • q (J.mkQ u) := by
      rw [N.mkQ.map_smul, hq]

theorem exists_pbw_relation_quotient_equiv_of_image
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
    (k p : LieSubalgebra ℂ g) (hc : IsCompl p.toSubmodule k.toSubmodule)
    (d : k →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (E : UniversalEnvelopingAlgebra ℂ p ≃ₗ[ℂ] compactLieInducedModule k d)
    (hE : ∀ u, E u = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl u • compactLieInducedGenerator k d 1)
    {S : Type*} (rel : S → UniversalEnvelopingAlgebra ℂ p) (w : S → compactLieInducedModule k d)
    (hrel : ∀ s, E (rel s) = w s)
    (hw : ∀ s (X : k), ∃ c : ℂ, UniversalEnvelopingAlgebra.ι ℂ (X : g) • w s = c • w s) :
    let J := Submodule.span (UniversalEnvelopingAlgebra ℂ p) (Set.range rel)
    let N := Submodule.span (UniversalEnvelopingAlgebra ℂ g) (Set.range w)
    ∃ q : (UniversalEnvelopingAlgebra ℂ p ⧸ J) ≃ₗ[ℂ] (compactLieInducedModule k d ⧸ N),
      (∀ u, q (J.mkQ u) = N.mkQ (E u)) ∧
      ∀ a x, q (a • x) = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl a • q x := by
  have he : w = fun s ↦ E (rel s) := (funext hrel).symm
  subst w
  exact exists_pbw_relation_quotient_equiv k p hc d E hE rel hw

end ClassicalFPP.SectionFive
