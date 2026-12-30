import ClassicalFPP.Inertia
import Mathlib.Analysis.Polynomial.Basic

noncomputable section

open Filter
open scoped Polynomial

namespace ClassicalFPP

/-- In the negativity step of Theorem 3.12, a polynomial diagonal with negative leading
coefficient yields a negative vector at zero when the negative index is constant.
The spaces of the specialized forms may vary with the parameter. -/
theorem exists_negative_at_zero_of_polynomial_diagonal
    {E : Set.Ici (0 : ℝ) → Type*} [∀ t, AddCommGroup (E t)]
    [∀ t, Module ℝ (E t)] [∀ t, FiniteDimensional ℝ (E t)]
    (Q : ∀ t, QuadraticForm ℝ (E t)) (w : ∀ t, E t)
    (p : ℝ[X]) (hp : 0 < p.degree) (hl : p.leadingCoeff < 0)
    (hw : ∀ t, Q t (w t) = p.eval (t : ℝ))
    (hi : ∀ t, sigNeg (Q t) = sigNeg (Q ⟨0, by simp⟩)) :
    ∃ v : E ⟨0, by simp⟩, Q ⟨0, by simp⟩ v < 0 := by
  have hneg := (p.tendsto_atBot_of_leadingCoeff_nonpos hp hl.le).eventually_lt_atBot 0
  obtain ⟨x, hx, hpx⟩ := ((eventually_ge_atTop (0 : ℝ)).and hneg).exists
  let t : Set.Ici (0 : ℝ) := ⟨x, hx⟩
  have ht : Q t (w t) < 0 := (hw t).trans_lt hpx
  have hne : w t ≠ 0 := by
    intro he
    simp [he] at ht
  have hline : ((-Q t).restrict (Submodule.span ℝ {w t})).PosDef := by
    intro v hv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.property
    have hval : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
    have ha0 : a ≠ 0 := fun h ↦ hval (by simpa [h] using ha.symm)
    change 0 < -(Q t v.val)
    rw [← ha, QuadraticMap.map_smul, smul_eq_mul, ← mul_neg]
    exact mul_pos (mul_self_pos.mpr ha0) (neg_pos.mpr ht)
  have hidx := le_sigNeg_of_negDef (Q := Q t) hline
  rw [finrank_span_singleton (K := ℝ) hne, hi t] at hidx
  obtain ⟨N, hN, hn⟩ := exists_finrank_eq_sigNeg_and_negDef (Q ⟨0, by simp⟩)
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hN.symm ▸ hidx :
    0 < Module.finrank ℝ N)
  exact ⟨v.val, neg_pos.mp (hn v hv)⟩

end ClassicalFPP
