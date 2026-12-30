import AlgebraicFPP.UnitarySpectralGap
import AlgebraicFPP.SpectralWeightedTrace

/-! The spectral inequalities of Theorems 3.1 and 3.2 in an arbitrary translated interval. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
open SpectralPolynomial SpectralPolynomial.MatrixUnit UnitaryRows
namespace UnitaryBlockDatum

variable {p q : ℕ} {d : UnitaryBlockDatum p q} {r : Bool}
  {a b : Fin d.length}

/-- The distinguished parameter selects a strict sign in the first
block. All of the other blocks of the interval lie below it. -/
def IntervalParameter (d : UnitaryBlockDatum p q) (a b : Fin d.length) (r : Bool) : Prop :=
  ∃ s, ((d.block a).spectralBlock r).Boundary s ∧
    ∀ k, a < k → k ≤ b → ((d.block k).spectralBlock r).Above s

theorem balanced_parameter (hd : d.IsValid) (hf : Fits (d.block a) r)
    (hx : ∀ i, 1/2 < (d.block a).exponent i) : d.IntervalParameter a a r := by
  obtain ⟨s,hs⟩ := UnitaryBlock.fits_boundary (hd.1 a) hf hx
  exact ⟨s,hs,fun _ h h' ↦ False.elim (h.not_ge h')⟩

theorem crossing_parameter (hd : d.IsValid) {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h)
    (low : (d.block b).content ≤ ℓ) (ab : a ≤ b) (r : Bool) (reach : d.Reaches a h)
    (stop : ∀ k, a < k → k ≤ b → ¬ d.Reaches k h) :
    d.IntervalParameter a b r := by
  have hc (k) (hk : k ≤ b) : (d.block k).content ≤ ℓ := (hd.2.1.monotone hk).trans low
  have gh (k) (j) : (d.block k).content + (d.block k).exponent j ≤ ℓ ∨
      h ≤ (d.block k).content + (d.block k).exponent j :=
    gap.2 _ ⟨k,Or.inl ⟨j,Or.inl rfl⟩⟩
  obtain ⟨s,hs,hg⟩ := UnitaryBlock.gap_boundary (hd.1 a) r gap.1 (hc a ab) (gh a) reach
  refine ⟨s,hg,fun k ha hb ↦ UnitaryBlock.below_boundary (hd.1 k) r gap.1 (hc k hb) ?_ hs⟩
  exact fun j ↦ (gh k j).resolve_right fun e ↦ stop k ha hb ⟨j,e⟩

theorem parallelogram_parameter (hd : d.IsValid) (hf : Fits (d.block a) r)
    (hx : d.ParallelogramExponents a) : d.IntervalParameter a a r := by
  rcases hx with hx|⟨S,hs,hh,hg⟩
  · exact balanced_parameter hd hf hx
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (d.block a).exponent hs
  let B := d.block a
  have hB : B.IsValid := hd.1 a
  have hn : min B.topSize B.bottomSize ≤ blockRowSize (!r) B := by
    cases r <;> simp [blockRowSize]
  let u : Fin (blockRowSize (!r) B) := ⟨i.val,i.isLt.trans_le hn⟩
  let x := B.spectralRow (!r)
  have he : x u = B.exponent i := B.padded_pair i
  have hu : 1 < x u := by rw [he]; exact hh i hi
  have h₀ (j) : 0 ≤ x j := B.padded_nonneg hB j
  have hb : BalancedTrace.Boundary x u := by
    refine ⟨by linarith,h₀,fun j ↦ by linarith [h₀ j],?_⟩
    intro j
    rw [he]
    change B.exponent i ≤ B.padded j.val ∨ B.padded j.val + 1 < B.exponent i
    rw [UnitaryBlock.padded]
    split
    · rename_i hl
      by_cases hj : (⟨j.val,hl⟩ : Fin (min B.topSize B.bottomSize)) ∈ S
      · exact .inl (hmin _ hj)
      exact .inr (by have e : 1 < B.exponent i - B.exponent ⟨j.val,hl⟩ := hg i hi _ hj; linarith)
    exact .inr (by linarith)
  have ha := B.rowOffset_range hB r
  exact ⟨_,(hb.block ha.1 (ha.2.trans_lt hu) (B.spectralRow r)).translate B.content,
    fun _ h h' ↦ False.elim (h.not_ge h')⟩

end UnitaryBlockDatum

end ClassicalFPP
