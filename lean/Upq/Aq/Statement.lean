import Upq.Aq.Induction

/-! # The character criterion of Theorem 1.3 -/

noncomputable section
open Langlands.RealCoveringGroups
open CategoryTheory ClassicalFPP

namespace Upq

/-- No Hermitian form, specified compact type or regularity is assumed. -/
def UnitaryPair.Theorem13 {p q : ℕ} (G : UnitaryPair p q) : Prop :=
  ∀ (X : Representations.{0} G.pair),
    X.IsHarishChandra → X.IsIrreducible →
    G.IntegralCharacter X →
      (X.IsUnitarizable G.context.conjugation ↔ Aq.Presentation G X)

namespace Aq
variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}

theorem compact_flag_fair (J : Columns) (h : ∀ c ∈ J, c.size = 1)
    (ha : Antitone (exponent J)) : Fair J := by
  have hr (L : Columns) (hs : L ⊆ J) : rank L = L.length := by
    have he : L.map Column.size = L.map (fun _ ↦ 1) :=
      List.map_congr_left fun c hc ↦ h c (hs hc)
    simp [rank,he]
  rw [Fair, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have he := ha (show (⟨i,hi⟩ : Fin J.length) ≤ ⟨j,hj⟩ from hij.le)
  have hx := h J[i] (List.getElem_mem hi)
  have hy := h J[j] (List.getElem_mem hj)
  simp only [exponent, hr _ (List.drop_subset _ _), List.length_drop] at he
  change J[j].low - ((J.length - (j+1) : ℕ) : ℤ) ≤
    J[i].low - ((J.length - (i+1) : ℕ) : ℤ) at he
  simp only [Column.center, Column.high, hx, hy]
  omega

end Aq
end Upq
