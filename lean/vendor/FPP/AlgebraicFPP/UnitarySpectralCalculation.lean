import AlgebraicFPP.UnitarySpectralInterval

/-! The two-row calculation in a graded representation with angular evaluation. -/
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
variable {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℝ Y]
  (D : Decomposition I (Fin d.length)) (E : Matrix I I (Module.End ℝ Y))
  (v : Y) (t u : Y →ₗ[ℝ] ℝ)

/-- The axes in either row are ordered by the ordinary split Borel.
The scalar $c$ is the original content after the normalization of
the ambient matrix. -/
def HasBlockEvaluation (d : UnitaryBlockDatum p q) (r : Bool)
    (D : Decomposition I (Fin d.length)) (E : Matrix I I (Module.End ℝ Y))
    (v : Y) (t : Y →ₗ[ℝ] ℝ) : Prop :=
  ∀ k, let B := d.block k
    let J := D.piece k
    ∃ L : Rows (↥J.axes) (blockRowSize (!r) B) (blockRowSize r B),
      L.sources = J.part (D.rowSet k false) ∧
      L.targets = J.part (D.rowSet k true) ∧
      L.Angular (J.matrix E + (-B.content) • 1) B.padded (B.rowOffset r) t v

variable {D E v t u}

theorem HasBlockEvaluation.identify (h : d.HasBlockEvaluation r D E v t)
    (he : Covariant E E) (k : Fin d.length) :
    D.localBlock E v t k = (d.block k).spectralBlock r := by
  obtain ⟨L,hs,ht,he'⟩ := h k
  rw [Decomposition.localBlock,← hs,← ht]
  exact he'.translated (he.cut _)

/-- The two forms of evaluation can be taken to be the real part
and the sum of the real and imaginary parts of one normalized complex
functional on the angular line. -/
theorem IntervalParameter.positive (hs : d.IntervalParameter a b r) (hab : a ≤ b)
    (he : Covariant E E) (hv : t v = 1)
    (hgrade : ∀ (p : ℝ[X]) (i j : I), D.grade i < D.grade j → aeval E p i j v = 0)
    (hline : ∀ k s p, let z := principalTrace E (D.rowSet k s) p v
      t z = u z → z = t z • v)
    (ht : d.HasBlockEvaluation r D E v t) (hu : d.HasBlockEvaluation r D E v u)
    (w : Fin d.length → Fin d.length → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hsupp : ∀ i j, w i j ≠ 0 → a ≤ i ∧ j ≤ b) (hp : 0 < w a a) :
    ∃ p, 0 < D.weighted E v t w p := by
  have h : D.InitialData E v t u :=
    ⟨he,hv,hgrade,hline,fun k ↦ (ht.identify he k).trans (hu.identify he k).symm⟩
  obtain ⟨s,ha,hb⟩ := hs
  apply h.positive_weighted (s := s) hab _ _ w hw hsupp hp
  · rwa [ht.identify he a]
  intro k hi hj
  rw [ht.identify he k]
  exact hb k hi hj

end UnitaryBlockDatum

end ClassicalFPP
