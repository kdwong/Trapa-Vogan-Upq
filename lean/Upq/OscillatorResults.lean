import Upq.OrdinaryOscillator

/-! # The tower of full theta lifts and the common finite Cartan measure -/

noncomputable section
open MeasureTheory
namespace Upq

/-- The tower and its common finite measure follow from the ordinary
realizations, without any hypothesis on limits of invariant forms. -/
theorem External.oscillator (D : Datum) (a b : ℤ) (hp : 0 < D.p) (hq : 0 < D.q) :
    ∃ (r s : ℕ) (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s),
      (r : ℤ) - s = a - b ∧
      ∃ ν : Measure (Cartan (min D.p D.q)), IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧
      ∃ F : ∀ n : ℕ, Fock D a b (r+n) (s+n),
        (∀ n, (F n).Cauchy) ∧ (∀ n, (F n).SeeSaw) ∧ (∀ n, (F n).Duality) ∧
        (∀ n, (F n).Pairing ν) ∧
        ∀ n, ∃ j : (F n).P.Inclusion (F (n+1)).P
          (Columns.standard (hr.trans (Nat.le_add_right r n)) (hs.trans (Nat.le_add_right s n))),
          (F n).TensorRule (F' := F (n+1)) j := by
  obtain ⟨μ,hl,ho,N,M,hM⟩ := External.ordinaryFock D a b hp hq
  obtain ⟨w,hm,hw,he,hf,hp'⟩ := Cartan.finite_density μ
  let r := D.p+D.q + N + (a-b).toNat
  let s := D.p+D.q + N + (b-a).toNat
  have hr : D.p+D.q ≤ r := by unfold r; omega
  have hs : D.p+D.q ≤ s := by unfold s; omega
  have hd : (r : ℤ) - s = a - b := by unfold r s; omega
  let F (n : ℕ) := M (r+n) (s+n) (by omega) (by omega) (by omega)
  have h (n : ℕ) := hM (r+n) (s+n) (by omega) (by omega) (by omega)
  refine ⟨r,s,hr,hs,hd,_,hf,hp',fun n ↦ (F n).rescale w,
    fun n ↦ (h n).1.cauchy,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨hc,hs',hi,hr'⟩ := (h n).2.1
    exact ⟨hc,hs',hi,hr'⟩
  · intro n
    obtain ⟨hm',hc⟩ := (h n).2.2.1
    exact ⟨hm',hc⟩
  · exact fun n ↦ ((h n).2.2.2.1 (by unfold r; omega)).pairing.rescale hm hw he
  · intro n
    obtain ⟨j,hj⟩ := (h n).2.2.2.2
    exact ⟨j,hj.tensor w⟩

theorem ThetaFamily.exists_of_oscillator (D : Datum) (a b : ℤ)
    (hp : 0 < D.p) (hq : 0 < D.q) : Nonempty (ThetaFamily D a b) := by
  obtain ⟨r,s,hr,hs,hd,ν,hf,ho,F,hc,hss,hdc,hp',hj⟩ := External.oscillator D a b hp hq
  choose j h using hj
  exact ⟨@ThetaFamily.mk D a b r s hr hs hd ν hf ho F hc (fun n ↦ (hss n).stable) hdc hp' j h⟩

end Upq
