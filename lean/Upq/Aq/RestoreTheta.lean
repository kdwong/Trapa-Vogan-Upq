import Upq.Aq.ThetaWeights
import Upq.Aq.OrderedDatum
import Upq.Aq.DesignatedType

/-! # Recovering the fine type and the split differential -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Vogan.Data
variable {p q : ℕ} {d : UnitaryBlockDatum p q} {D : Data p q}

private theorem size_cases {b : UnitaryBlock} (hv : b.IsValid) :
    b.topSize = b.bottomSize ∨ b.topSize + 1 = b.bottomSize ∨ b.bottomSize + 1 = b.topSize := by
  have he := hv.2.1
  cases h : b.shape <;> simp only [h] at he <;> tauto

private theorem restore_shape {b : UnitaryBlock} (hv : b.IsValid) (k : Fin D.length)
    (hr : D.r k = b.topSize) (hs : D.s k = b.bottomSize)
    (ha : D.a k - D.b k = unitaryOrientationStep b) : D.shape k = b.shape := by
  have he := hv.2.1
  unfold shape
  cases h : b.shape <;> simp only [h,unitaryOrientationStep] at he ha <;>
    split_ifs <;> first | rfl | omega

/-- Subtract the half-trace on the nilradical and take the two
integral determinant weights. The split differential is twice the
exponent on the positive isotropic line. -/
theorem recover (hd : d.IsValid) : ∃ D : Data p q, D.Standard ∧ D.datum = d := by
  choose a ha using fun k ↦ (Blocks.levi_integral (Blocks.valid hd) hd.2.1 k).1
  choose b hb using fun k ↦ (Blocks.levi_integral (Blocks.valid hd) hd.2.1 k).2
  let E : Data p q := ⟨d.length,fun k ↦ (d.block k).topSize,
    fun k ↦ (d.block k).bottomSize,d.topBlock,d.bottomBlock,a,b,
    fun k i ↦ 2 * (d.block k).exponent i⟩
  have hdiff (k) : E.a k - E.b k = unitaryOrientationStep (d.block k) := by
    change a k - b k = _
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sub,unitaryOrientationStep_cast,← ha,← hb]
    ring
  have hcontent (k : Fin d.length) : E.lambda k = (d.block k).content := by
    have hρ : d.rhoRadical k = (E.trace k : ℝ) / 2 := E.radical k
    change ((a k + b k : ℤ) : ℝ) / 2 + (E.trace k : ℝ) / 2 = _
    rw [Int.cast_add,← ha,← hb,← hρ,UnitaryBlockDatum.leviContent]
    ring
  have he (k : Fin d.length) : E.datum.block k = d.block k := by
    have hγ : E.angular k + E.trace k = (d.block k).twiceContent := by
      have hc := (E.content k).trans (hcontent k)
      exact Int.cast_injective (α := ℝ) ((div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp hc)
    have hs := restore_shape (D := E) (hd.1 k) k rfl rfl (hdiff k)
    change UnitaryBlock.mk (d.block k).topSize (d.block k).bottomSize
      (E.angular k + E.trace k) (E.shape k) (fun i ↦ 2 * (d.block k).exponent i / 2) = _
    rw [hγ,hs,show (fun i ↦ 2 * (d.block k).exponent i / 2) = (d.block k).exponent from by
      funext i; ring]
  refine ⟨E,⟨fun k ↦ (hd.1 k).1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,
    hd.2.2.2.2.2.1,?_,?_,?_,?_,?_⟩,?_⟩
  · intro k i j
    apply Fin.ext
    have hs : E.r k = E.s k ∨ E.r k + 1 = E.s k ∨ E.s k + 1 = E.r k := size_cases (hd.1 k)
    omega
  · intro k
    have hb := unitaryOrientationStep_bounds (d.block k)
    have he := (hd.1 k).2.1
    have ht := hdiff k
    have hr : E.r k = (d.block k).topSize := rfl
    have hs : E.s k = (d.block k).bottomSize := rfl
    have hu : E.r k ≠ E.s k → E.a k = E.b k := by
      intro hn
      cases h : (d.block k).shape <;>
        simp only [h,unitaryOrientationStep] at he ht <;> omega
    exact ⟨fun _ ↦ abs_le.mpr (by omega),
      fun h ↦ by unfold angular; rw [hu h.ne']; ring,
      fun h ↦ by unfold angular; rw [hu h.ne]; ring⟩
  · exact fun i j h ↦ by rw [hcontent,hcontent]; exact hd.2.1 h
  · exact fun k i j h ↦ mul_le_mul_of_nonneg_left ((hd.1 k).2.2.1 h) (by norm_num)
  · exact fun k i ↦ mul_nonneg (by norm_num) ((hd.1 k).2.2.2 i)
  exact congrArg (fun f ↦ UnitaryBlockDatum.mk d.length f d.topBlock d.bottomBlock) (funext he)

end Upq.Aq.Vogan.Data
end
