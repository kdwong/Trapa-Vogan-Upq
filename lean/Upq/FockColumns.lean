import Upq.FockDegrees

/-! # Stability of the minimal-degree highest vectors under insertion -/

noncomputable section
open ClassicalFPP
namespace Upq.PolynomialSpace.Inclusion
open Upq.Compact
variable {r s : ℕ} {a b : ℤ} {P : PolynomialSpace r s a b}
    {R : PolynomialSpace (r+1) (s+1) a b} {c : Columns r s} (f : P.Inclusion R c)

theorem old_action {μ : Dominant r s} {ν : Dominant (r+1) (s+1)}
    (he : ∀ i, entry ν.val (c.old i) = entry μ.val i)
    {x : P.V} (hx : x ∈ highest P.E μ) {i j} (hij : Precedes (c.old i) (c.old j)) :
    R.E (c.old i) (c.old j) (f.map x) =
      (if c.old i = c.old j then (entry ν.val (c.old i) : ℂ) else 0) • f.map x := by
  have h := (c.precedes i j).mp hij
  rw [f.old i j (same_row h), hx i j h, map_smul, he]
  simp only [c.injective.eq_iff]

theorem preserves_initial {μ : Dominant r s} {ν : Dominant (r+1) (s+1)}
    (he : ∀ i, entry ν.val (c.old i) = entry μ.val i)
    (ht : entry ν.val (.inl c.top) = a) (hb : entry ν.val (.inr c.bottom) = b)
    (hd : degree a b μ.val = degree a b ν.val)
    {x : P.V} (hx : x ∈ P.initial μ) : f.map x ∈ R.initial ν := by
  have hg : f.map x ∈ R.grade (degree a b ν.val) := hd ▸ f.grade _ _ hx.1
  have hw : HasWeight R.E ν.val (f.map x) := by
    intro i
    rcases c.exhaustive i with ⟨j,rfl⟩|rfl|rfl
    · have hj : Precedes j j := by cases j <;> exact le_rfl
      simpa only [if_true] using f.old_action he hx.2 ((c.precedes j j).mpr hj)
    · rw [f.top, ht, Complex.ofReal_intCast]
    · rw [f.bottom, hb, Complex.ofReal_intCast]
  have hz (i) (h : i = Sum.inl c.top ∨ i = Sum.inr c.bottom) :
      entry ν.val i = entry (vacuum (r+1) (s+1) a b) i := by
    rcases h with rfl|rfl
    · exact ht
    · exact hb
  refine ⟨hg,?_⟩
  intro i j hij
  by_cases h : i = j
  · subst j
    simpa using hw i
  rcases c.exhaustive i with ⟨k,rfl⟩ | hnew
  · rcases c.exhaustive j with ⟨l,rfl⟩ | hnew
    · exact f.old_action he hx.2 hij
    · rw [if_neg h, zero_smul]
      exact R.kill_across_vacuum hg hw hij h (.inr (hz _ hnew))
  · rw [if_neg h, zero_smul]
    exact R.kill_across_vacuum hg hw hij h (.inl (hz _ hnew))

theorem preserves_shape {p q : ℕ} (hr : p+q ≤ r) (hs : p+q ≤ s)
    {P : PolynomialSpace r s 0 ((q : ℤ)-p)}
    {R : PolynomialSpace (r+1) (s+1) 0 ((q : ℤ)-p)}
    (g : P.Inclusion R (Columns.standard hr hs))
    (Q : Shape p q) {x : P.V} (hx : x ∈ P.initial (Q.target r s)) :
    g.map x ∈ R.initial (Q.target (r+1) (s+1)) := by
  apply g.preserves_initial (Columns.old_entries hr hs Q) _ _ _ hx
  · simpa using Columns.new_top hr hs Q
  · simpa using Columns.new_bottom hr hs Q
  · rw [Q.target_degree hr hs, Q.target_degree (by omega) (by omega)]

end Upq.PolynomialSpace.Inclusion
