import Upq.SeeSaw

/-! # External results on the ordinary oscillator representation

All statements below refer to the same Fock realization, Haar measure,
and natural map to coinvariants. See External/Oscillator.md for the
choices of coordinates, twists, measures, and references. -/

noncomputable section
open MeasureTheory
namespace Upq

/-- The oscillator representation for a unitary dual pair with its
orthogonal direct sum rule (Folland, Ch. 4), the compact harmonic
decomposition and stable see-saw reciprocity (Loke–Ma, Proposition 2.1),
the minimal-degree and infinitesimal-character correspondences of
Howe and Przebinda (Paul, §2), and the convergent pairing (Sun–Zhu,
§2, (2.1)–(2.3)). The source is allowed to be nonunitary. -/
axiom External.oscillator (D : Datum) (a b : ℤ) (_ : 0 < D.p) (_ : 0 < D.q) :
    ∃ (r s : ℕ) (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s),
      (r : ℤ) - s = a - b ∧
      ∃ ν : Measure (Cartan (min D.p D.q)), IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧
      ∃ F : ∀ n : ℕ, Fock D a b (r+n) (s+n),
        (∀ n, (F n).Cauchy) ∧ (∀ n, (F n).SeeSaw) ∧ (∀ n, (F n).Duality) ∧
        (∀ n, (F n).Pairing ν) ∧
        ∀ n, ∃ j : (F n).P.Inclusion (F (n+1)).P
          (Columns.standard (hr.trans (Nat.le_add_right r n)) (hs.trans (Nat.le_add_right s n))),
          (F n).TensorRule (F' := F (n+1)) j

theorem ThetaFamily.exists_of_oscillator (D : Datum) (a b : ℤ)
    (hp : 0 < D.p) (hq : 0 < D.q) : Nonempty (ThetaFamily D a b) := by
  obtain ⟨r,s,hr,hs,hd,ν,hf,ho,F,hc,hss,hdc,hp',hj⟩ := External.oscillator D a b hp hq
  choose j h using hj
  exact ⟨@ThetaFamily.mk D a b r s hr hs hd ν hf ho F hc (fun n ↦ (hss n).stable) hdc hp' j h⟩

end Upq
