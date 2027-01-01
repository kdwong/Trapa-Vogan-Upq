import Upq.Aq.CommonRefinement
import Upq.Aq.FibreCharacter

/-! # Two realizations of a standard module -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical
namespace Upq.Aq
open Angular Pf.Isotropic
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D : Vogan.Data p q} {γ : Weight q} {t : Fin q → ℝ} {κ : Weight (p-q)}
  {L : Space (p-q)}

/-- Change of realization of the full sub-type standard module.
Adams–van Leeuwen–Trapa–Vogan, Theorems 9.2 and 9.4, applied to the
refinement by the compact torus in the Levi and in the ambient group,
with Vogan, Corollary 6.3.10. -/
axiom External.transferOfStandards (h : D.Standard)
    {δ : Pf.AllSlots q (p-q) ≃ D.Index} (hm : D.Comparison δ γ t κ)
    (hl : L.Simple κ) (hy : D.Series G .negative D.degree Y) :
    ∃ a : Axes p q, Nonempty (Induced a 1 (Fibre.principal 1 γ t L) Y)

/-- Harish-Chandra–Bruhat comparison, Vogan, Theorem 4.1.4,
for a real minimal parabolic with compact residual factor. -/
axiom External.realComparison {a : Axes p q} (hl : L.Simple κ)
    (hy : Induced a 1 (Fibre.principal 1 γ t L) Y) :
    ∃ (N : Representations.{0} G.pair) (b : Axes p q) (A : Pf.Virtual G),
      Nonempty (Induced b 1 (Fibre.principal 1 γ (-t) L) N) ∧
        Pf.Series G Y A ∧ Pf.Series G N A

theorem Vogan.Data.Standard.real_series (h : D.Standard) (hc : X.IsHarishChandra)
    (hi : X.IsIrreducible) {μ : Dominant p q} (hw : μ.val = D.weight)
    (ho : G.Occurs X μ) (hs : G.coords.InInducedSeries D.datum X)
    {δ : Pf.AllSlots q (p-q) ≃ D.Index} (hm : D.Matches δ γ (-t) κ)
    (hl : L.Simple κ) :
    ∃ (N : Representations.{0} G.pair) (a : Axes p q),
      Nonempty (Induced a 1 (Fibre.principal 1 γ t L) N) ∧ X.IsSubquotient N := by
  obtain ⟨Y,hy,hx⟩ := Vogan.Data.change h hc hi hw ho (h.selects_iff.mp hs) .negative
  obtain ⟨a,⟨H⟩⟩ := External.transferOfStandards h (hm.comparison h hl.dominant) hl hy
  obtain ⟨N,b,A,hn,h₁,h₂⟩ := External.realComparison hl H
  rw [neg_neg] at hn
  let V : Pf.SimpleObject G := ⟨X,hc,hi⟩
  exact ⟨N,b,hn,(h₂.subquotient_iff V).mpr ((h₁.subquotient_iff V).mp hx)⟩

end Upq.Aq
end
