import Upq.Aq.Recovery
import Upq.Aq.CompactBorel
import Upq.Aq.Retraction
import Upq.Realization

/-! # The reduction of Theorem 1.3 to a trivial upper row -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq

/-- The only case of Theorem 21.1 needed here. In particular, the
lower rank is strictly greater than twice the upper rank. -/
def UpperCriterion : Prop :=
  ∀ {p q : ℕ}, 0 < p → 2*p < q → ∀ (G : UnitaryPair p q) (X : Representations.{0} G.pair),
    X.IsHarishChandra → X.IsIrreducible → G.IntegralCharacter X →
    X.IsUnitarizable G.context.conjugation → UpperFixed G X → Presentation G X

variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}

/-- Lemma 30.1 furnishes two different types. The type with trivial
upper row supplies a presentation, while the other type determines
the rows occupied by the two exterior groups in this presentation. -/
theorem of_upper (h : UpperCriterion) (hp : 0 < p) (hq : 0 < q)
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hs : G.IntegralCharacter X)
    (hu : X.IsUnitarizable G.context.conjugation) : Presentation G X := by
  obtain ⟨L,hl⟩ := spectrum_iff.mp hs
  obtain ⟨x,y,ho⟩ := some_type (G := G) hc hi
  obtain ⟨M,hM⟩ := large_exists p q x y L
  have hm := hM M le_rfl
  obtain ⟨H⟩ := Upq.External.standardPair p (q+2*p)
  obtain ⟨Y,he⟩ := extend_lower G H hp M X
  obtain ⟨hy,hiy,huy,hpair⟩ := he.good_range hc hi hl hm.gaps.good
  have hey := he.spectrum hl
  obtain ⟨hw,hf⟩ := (Cauchy.euler hc hy hpair).enlarge ho hm
  have ha := h hp (by omega) H Y hy hiy (spectrum_iff.mpr ⟨_,hey⟩) (huy hu) hf
  obtain ⟨V,hv,hiv,hsv,hpv,_,hev⟩ := retract G hp hl.card ho.rows.2.1 hm hey hw ha
  obtain ⟨_,he⟩ := he
  obtain ⟨e⟩ := recover (m := p) hc hi hl hv hiv hsv hm.gaps he hev hiy hiy
    (Iso.refl Y)
  exact hpv.transport e

theorem reduction (h : UpperCriterion) (G : UnitaryPair p q) : G.Theorem13 := by
  intro X hc hi hs
  by_cases hk : p = 0 ∨ q = 0
  · exact compact_iff hc hi hk
  exact ⟨of_upper h (by omega) (by omega) hc hi hs, Presentation.unitary⟩

end Upq.Aq
