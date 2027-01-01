import Upq.Aq.ThetaData

/-! # From a fine type to the two rows of a unitary block datum -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour Finset
open scoped Classical
namespace Upq.Aq.Vogan.Data
variable {p q : ℕ} {D : Data p q}

theorem Standard.sizes (h : D.Standard) (k) :
    D.r k = D.s k ∨ D.r k + 1 = D.s k ∨ D.s k + 1 = D.r k := by
  by_contra hn
  have he := h.quasisplit k ⟨0,by omega⟩ ⟨1,by omega⟩
  exact absurd (congrArg Fin.val he) (by decide : (0:ℕ) ≠ 1)

theorem Standard.unpaired (h : D.Standard) (k) (hne : D.r k ≠ D.s k) :
    D.a k = D.b k := by
  have ⟨_,hu,hv⟩ := h.fine k
  unfold angular at hu hv
  omega

theorem Standard.difference (h : D.Standard) (k) :
    D.a k = D.b k ∨ D.a k = D.b k + 1 ∨ D.b k = D.a k + 1 := by
  by_cases he : D.r k = D.s k
  · have hn := h.nonempty k
    have := abs_le.mp ((h.fine k).1 ⟨0,by omega⟩)
    omega
  exact Or.inl (h.unpaired k he)

variable (D)

def shape (k : Fin D.length) : UnitaryBlockShape :=
  if D.r k ≠ D.s k then .trapezoid
  else if D.b k < D.a k then .parallelogramPlus
  else if D.a k < D.b k then .parallelogramMinus
  else .rectangle

/-- Each paired entry records half the differential on the split
axis. The content is the compact parameter after induction. -/
abbrev datum : UnitaryBlockDatum p q where
  length := D.length
  block k := ⟨D.r k,D.s k,D.angular k + D.trace k,D.shape k,fun i ↦ D.t k i / 2⟩
  topBlock := D.top
  bottomBlock := D.bottom

theorem content (k : Fin D.length) : (D.datum.block k).content = D.lambda k := by
  change ((D.angular k + D.trace k : ℤ) : ℝ) / 2 = _
  rw [Int.cast_add,add_div]
  rfl

theorem radical (k : Fin D.length) : D.datum.rhoRadical k = (D.trace k : ℝ) / 2 := by
  simp [datum,UnitaryBlockDatum.rhoRadical,trace,sub_div]

theorem levi (k : Fin D.length) : D.datum.leviContent k = D.central k := by
  rw [UnitaryBlockDatum.leviContent,D.content,D.radical,Data.lambda,add_sub_cancel_right]

theorem exponent (i : D.Index) : D.datum.splitExponent i = D.radial i := rfl

theorem topShift (k : Fin D.length) : D.datum.noncompactShift true k = (D.shift D.s k : ℝ) := by
  simp [datum,UnitaryBlockDatum.noncompactShift,shift]

theorem bottomShift (k : Fin D.length) : D.datum.noncompactShift false k = (D.shift D.r k : ℝ) := by
  simp [datum,UnitaryBlockDatum.noncompactShift,shift]

variable {D}

theorem Standard.offset (h : D.Standard) (k) :
    (D.datum.block k).orientationOffset = ((D.a k : ℝ) - D.b k)/2 := by
  change (match D.shape k with
    | .parallelogramPlus => (1:ℝ)/2
    | .parallelogramMinus => -(1/2)
    | _ => 0) = _
  by_cases hr : D.r k = D.s k
  · rcases h.difference k with e|e|e <;> simp [shape,hr,e]
    ring
  simp [shape,hr,h.unpaired k hr]

theorem Standard.weight_eq (h : D.Standard) : D.datum.lowestWeight = D.weight := by
  unfold UnitaryBlockDatum.lowestWeight weight
  congr 1
  · funext i
    change D.datum.leviContent (D.top i) + (D.datum.block (D.top i)).orientationOffset +
      D.datum.noncompactShift true (D.top i) = ((D.a (D.top i) + D.shift D.s (D.top i) : ℤ) : ℝ)
    rw [D.levi,h.offset,D.topShift,central,angular,Int.cast_add,Int.cast_add]
    ring
  funext i
  change D.datum.leviContent (D.bottom i) - (D.datum.block (D.bottom i)).orientationOffset +
    D.datum.noncompactShift false (D.bottom i) = ((D.b (D.bottom i) + D.shift D.r (D.bottom i) : ℤ) : ℝ)
  rw [D.levi,h.offset,D.bottomShift,central,angular,Int.cast_add,Int.cast_add]
  ring

theorem Standard.valid (h : D.Standard) : D.datum.IsValid := by
  have hv (k : Fin D.length) : (D.datum.block k).IsValid := by
    refine ⟨h.nonempty k,?_,fun i j hij ↦ div_le_div_of_nonneg_right (h.chamber k hij)
      (by norm_num),fun i ↦ div_nonneg (h.nonnegative k i) (by norm_num)⟩
    have hs := h.sizes k
    dsimp only [datum,shape]
    split_ifs <;> simp only <;> tauto
  have hp : StrictMono fun k ↦ (D.datum.block k).content := by
    simpa only [D.content] using! h.positive
  refine ⟨hv,hp,h.rows,h.columns,h.top,h.bottom,
    unitaryDatum_lowest_dominant_of_integral _ hv hp h.rows h.columns h.top h.bottom ?_ ?_⟩
  · intro i
    rw [h.weight_eq]
    exact ⟨_,rfl⟩
  intro i
  rw [h.weight_eq]
  exact ⟨_,rfl⟩

end Upq.Aq.Vogan.Data
end
