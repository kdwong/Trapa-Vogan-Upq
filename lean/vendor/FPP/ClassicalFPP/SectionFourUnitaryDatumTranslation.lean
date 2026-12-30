import ClassicalFPP.UnitaryBlockCharacters

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

/-- Integral translation of both compact rows by the same determinant weight. -/
def translateUnitaryWeight {p q : ℕ} (μ : UnitaryWeight p q) (a : ℤ) : UnitaryWeight p q :=
  ⟨fun i ↦ μ.top i + a, fun j ↦ μ.bottom j + a⟩

/-- Translation retains the shape, row sizes and every assigned split exponent. -/
def translateUnitaryBlock (b : UnitaryBlock) (a : ℤ) : UnitaryBlock :=
  { b with twiceContent := b.twiceContent + 2 * a }

/-- Translation of a complete unitary block datum, with its coordinate assignments fixed. -/
def translateUnitaryDatum {p q : ℕ} (d : UnitaryBlockDatum p q) (a : ℤ) : UnitaryBlockDatum p q :=
  { d with block := fun k ↦ translateUnitaryBlock (d.block k) a }

theorem translateUnitaryBlock_content (b : UnitaryBlock) (a : ℤ) :
    (translateUnitaryBlock b a).content = b.content + a := by
  simp only [translateUnitaryBlock, UnitaryBlock.content, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat]
  ring

theorem translateUnitaryBlock_valid (b : UnitaryBlock) (a : ℤ) :
    (translateUnitaryBlock b a).IsValid ↔ b.IsValid := Iff.rfl

theorem translateUnitaryWeight_add {p q : ℕ} (μ : UnitaryWeight p q) (a b : ℤ) :
    translateUnitaryWeight (translateUnitaryWeight μ a) b = translateUnitaryWeight μ (a + b) := by
  cases μ
  simp only [translateUnitaryWeight, Int.cast_add]
  congr 1 <;> funext i <;> simp only [add_assoc]

theorem translateUnitaryWeight_zero {p q : ℕ} (μ : UnitaryWeight p q) :
    translateUnitaryWeight μ 0 = μ := by
  cases μ
  simp [translateUnitaryWeight]

private theorem translateUnitaryWeight_dominant_forward {p q : ℕ} (μ : UnitaryWeight p q)
    (a : ℤ) (hμ : μ.IsDominantIntegral) : (translateUnitaryWeight μ a).IsDominantIntegral := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    change μ.top j + (a : ℝ) ≤ μ.top i + (a : ℝ)
    linarith [hμ.1 hij]
  · intro i j hij
    change μ.bottom j + (a : ℝ) ≤ μ.bottom i + (a : ℝ)
    linarith [hμ.2.1 hij]
  · intro i
    obtain ⟨b, hb⟩ := hμ.2.2.1 i
    exact ⟨b + a, by simp [translateUnitaryWeight, hb]⟩
  · intro j
    obtain ⟨b, hb⟩ := hμ.2.2.2 j
    exact ⟨b + a, by simp [translateUnitaryWeight, hb]⟩

theorem translateUnitaryWeight_dominant_iff {p q : ℕ} (μ : UnitaryWeight p q) (a : ℤ) :
    (translateUnitaryWeight μ a).IsDominantIntegral ↔ μ.IsDominantIntegral := by
  constructor
  · intro h
    have e := translateUnitaryWeight_dominant_forward _ (-a) h
    simpa only [translateUnitaryWeight_add, add_neg_cancel, translateUnitaryWeight_zero] using e
  · exact translateUnitaryWeight_dominant_forward μ a

theorem translateUnitaryDatum_rho {p q : ℕ} (d : UnitaryBlockDatum p q) (a : ℤ)
    (k : Fin d.length) :
    (translateUnitaryDatum d a).rhoRadical k = d.rhoRadical k := rfl

theorem translateUnitaryDatum_noncompactShift {p q : ℕ} (d : UnitaryBlockDatum p q) (a : ℤ)
    (row : Bool) (k : Fin d.length) :
    (translateUnitaryDatum d a).noncompactShift row k = d.noncompactShift row k := rfl

private theorem unitaryWeight_eq_of_rows {p q : ℕ} {α β : UnitaryWeight p q}
    (ht : α.top = β.top) (hb : α.bottom = β.bottom) : α = β := by
  cases α
  cases β
  congr 1 <;> assumption

theorem translateUnitaryDatum_lowestWeight {p q : ℕ} (d : UnitaryBlockDatum p q) (a : ℤ) :
    (translateUnitaryDatum d a).lowestWeight = translateUnitaryWeight d.lowestWeight a := by
  apply unitaryWeight_eq_of_rows <;> funext i
  · change (translateUnitaryBlock (d.block (d.topBlock i)) a).content - _ + _ + _ = _
    rw [translateUnitaryBlock_content]
    change (d.block (d.topBlock i)).content + (a : ℝ) - d.rhoRadical _ +
      (d.block _).orientationOffset + d.noncompactShift true _ =
        (d.block _).content - d.rhoRadical _ + (d.block _).orientationOffset +
          d.noncompactShift true _ + (a : ℝ)
    dsimp only [translateUnitaryDatum]
    ring
  · change (translateUnitaryBlock (d.block (d.bottomBlock i)) a).content - _ - _ + _ = _
    rw [translateUnitaryBlock_content]
    change (d.block (d.bottomBlock i)).content + (a : ℝ) - d.rhoRadical _ -
      (d.block _).orientationOffset + d.noncompactShift false _ =
        (d.block _).content - d.rhoRadical _ - (d.block _).orientationOffset +
          d.noncompactShift false _ + (a : ℝ)
    dsimp only [translateUnitaryDatum]
    ring

theorem translateUnitaryDatum_valid_iff {p q : ℕ} (d : UnitaryBlockDatum p q) (a : ℤ) :
    (translateUnitaryDatum d a).IsValid ↔ d.IsValid := by
  have hmono : StrictMono (fun k ↦ ((translateUnitaryDatum d a).block k).content) ↔
      StrictMono (fun k ↦ (d.block k).content) := by
    simp only [translateUnitaryDatum, translateUnitaryBlock_content, StrictMono, add_lt_add_iff_right]
  simp only [UnitaryBlockDatum.IsValid, translateUnitaryDatum_lowestWeight,
    translateUnitaryWeight_dominant_iff, hmono, translateUnitaryBlock_valid]
  rfl

theorem translateUnitaryDatum_splitExponent {p q : ℕ} (d : UnitaryBlockDatum p q) (a : ℤ)
    (i : d.SplitSlot) : (translateUnitaryDatum d a).splitExponent i = d.splitExponent i := rfl

theorem translateUnitaryDatum_splitRho {p q : ℕ} (d : UnitaryBlockDatum p q) (a : ℤ)
    (i : d.SplitSlot) : (translateUnitaryDatum d a).splitRho i = d.splitRho i := rfl

theorem translateUnitaryDatum_leviContent {p q : ℕ} (d : UnitaryBlockDatum p q) (a : ℤ)
    (k : Fin d.length) : (translateUnitaryDatum d a).leviContent k = d.leviContent k + a := by
  change (translateUnitaryBlock (d.block k) a).content - d.rhoRadical k = _
  rw [translateUnitaryBlock_content]
  unfold UnitaryBlockDatum.leviContent
  ring

theorem translateUnitaryDatum_inductionDegree {p q : ℕ} (d : UnitaryBlockDatum p q) (a : ℤ) :
    (translateUnitaryDatum d a).inductionDegree = d.inductionDegree := rfl

/-- The translated normalized inducing differential differs by the trace character. -/
theorem translateUnitaryDatum_inducingCoefficient {p q : ℕ} (d : UnitaryBlockDatum p q)
    (a : ℤ) (i : d.SplitSlot) :
    (translateUnitaryDatum d a).leviContent i.1 +
        (translateUnitaryDatum d a).splitExponent i + (translateUnitaryDatum d a).splitRho i =
      d.leviContent i.1 + d.splitExponent i + d.splitRho i + a := by
  rw [translateUnitaryDatum_leviContent, translateUnitaryDatum_splitExponent,
    translateUnitaryDatum_splitRho]
  ring

end ClassicalFPP.SectionFour
