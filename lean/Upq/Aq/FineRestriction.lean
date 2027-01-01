import Upq.Aq.FineCartan

/-! # A change of determinant exponents preserving the Cartan character -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Vogan.Data
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {D : Data p q}
  {X : Representations.{0} G.pair}

/-- The inducing characters agree on the paired circles and on
the residual circles. The split differential is kept fixed. -/
structure Extends (D : Data p q) (a b : Fin D.length → ℤ) : Prop where
  paired : ∀ k, a k + b k = D.angular k
  upper : ∀ k, D.s k < D.r k → a k = D.a k
  lower : ∀ k, D.r k < D.s k → b k = D.b k

variable {a b : Fin D.length → ℤ}

def replace (D : Data p q) (a b : Fin D.length → ℤ) : Data p q :=
  { D with a := a, b := b }

theorem Extends.angular (h : D.Extends a b) :
    (D.replace a b).angular = D.angular := funext h.paired

theorem Extends.differential (h : D.Extends a b) (c : Chamber) :
    (D.replace a b).differential c = D.differential c := by
  funext v
  unfold Data.differential central
  rw [h.angular]
  rfl

theorem Extends.compact (h : D.Extends a b) :
    (D.replace a b).compact = D.compact := by
  funext v
  rcases v with ⟨k,i⟩
  unfold Data.compact
  rw [h.angular]
  dsimp only [replace]
  refine if_congr Iff.rfl rfl ?_
  refine if_ctx_congr Iff.rfl (fun hk ↦ ?_) (fun _ ↦ rfl)
  exact if_ctx_congr Iff.rfl (h.upper k) (fun hl ↦ h.lower k (by omega))

theorem Extends.series (h : D.Extends a b) (c : Chamber) (n : ℕ) :
    (D.replace a b).Series G c n X ↔ D.Series G c n X := by
  unfold Series seriesAt line
  rw [h.differential,h.compact]
  rfl

theorem Cartan.standard (h : D.Cartan) (he : D.Extends a b)
    (hr : ∀ k, ∀ _ : Fin (min (D.r k) (D.s k)), |a k - b k| ≤ 1) :
    (D.replace a b).Standard := by
  refine ⟨h.nonempty,h.rows,h.columns,h.top,h.bottom,h.quasisplit,?_,?_,?_,?_⟩
  · intro k
    refine ⟨hr k,?_,?_⟩
    · intro hk
      rw [he.angular]
      exact (congrArg (2 * ·) (he.upper k hk)).trans (h.upper k hk)
    intro hk
    rw [he.angular]
    exact (congrArg (2 * ·) (he.lower k hk)).trans (h.lower k hk)
  · unfold Data.lambda central
    rw [he.angular]
    exact h.positive
  · exact fun k _ _ h₁ ↦ neg_le_neg_iff.mp (h.negative k h₁)
  exact fun k i ↦ neg_nonpos.mp (h.chamber k i)

namespace CompactRows
variable (A : D.CompactRows)

/-- Addition of twice the noncompact half-sum, as in Vogan, Lemma
6.5.4, before identifying the highest weight on each factor. -/
def Translates (μ : UnitaryWeight p q) : Prop :=
  (∀ i, ∃ j, μ.top i = ((A.x (D.top i) j + D.shift D.s (D.top i) : ℤ) : ℝ)) ∧
  (∀ i, ∃ j, μ.bottom i = ((A.y (D.bottom i) j + D.shift D.r (D.bottom i) : ℤ) : ℝ))

/-- Passing to the determinant characters of the fine type leaves the
complete principal series unchanged, including all split parameters. -/
theorem Fine.standard {A : D.CompactRows} (h : A.Fine) (hd : D.Cartan)
    {μ : UnitaryWeight p q} (ht : A.Translates μ)
    (hs : D.Series G .negative D.degree X) :
    ∃ E : Data p q, E.Standard ∧ μ = E.weight ∧ E.Series G .negative E.degree X := by
  choose a b hx hy h₁ h₂ h₃ h₄ using h.characters
  have he : D.Extends a b := ⟨h₁,h₃,h₄⟩
  refine ⟨D.replace a b,hd.standard he h₂,?_,(he.series _ _).mpr hs⟩
  obtain ⟨u,v⟩ := μ
  congr 1
  · funext i
    obtain ⟨j,hj⟩ := ht.1 i
    rw [hx _ j] at hj
    exact hj
  funext i
  obtain ⟨j,hj⟩ := ht.2 i
  rw [hy _ j] at hj
  exact hj

end CompactRows
end Upq.Aq.Vogan.Data
end
