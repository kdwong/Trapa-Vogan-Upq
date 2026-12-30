import Upq.FormRange
import Mathlib.Analysis.Normed.Ring.Units

/-! # Continuous solution of an invertible family of linear equations -/

noncomputable section
open LinearMap Set
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A continuous family of bijective endomorphisms admits continuous inverses. -/
theorem continuous_solve (D : ℝ → V →L[ℂ] V) (hc : Continuous D)
    (ho : ∀ t, Function.Surjective (D t)) :
    ∃ R : ℝ → Module.End ℂ V, Continuous (fun p : ℝ × V ↦ R p.1 p.2) ∧
      ∀ t x, D t (R t x) = x := by
  let := FiniteDimensional.complete ℂ V
  have hu (t) : IsUnit (D t) := by
    let e := LinearEquiv.ofBijective (D t).toLinearMap
      ⟨LinearMap.injective_iff_surjective.mpr (ho t), ho t⟩
    let L := toContinuousLinearMap e.symm.toLinearMap
    refine ⟨⟨D t,L,?_,?_⟩,rfl⟩
    · exact ContinuousLinearMap.ext (fun x ↦ e.apply_symm_apply x)
    · exact ContinuousLinearMap.ext (fun x ↦ e.symm_apply_apply x)
  have hi : Continuous (fun t ↦ Ring.inverse (D t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ha := NormedRing.inverse_continuousAt (hu t).unit
    rw [IsUnit.unit_spec] at ha
    exact ha.comp hc.continuousAt
  refine ⟨fun t ↦ (Ring.inverse (D t)).toLinearMap,
    (hi.comp continuous_fst).clm_apply continuous_snd,fun t x ↦ ?_⟩
  change (D t * Ring.inverse (D t)) x = x
  rw [Ring.mul_inverse_cancel _ (hu t)]
  rfl

end Upq.Hermitian
