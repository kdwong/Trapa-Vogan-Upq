import ClassicalFPP.SectionFourCompactLeviComplexEvaluation
import ClassicalFPP.SectionFourCompactHopfEquivalence
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints

noncomputable section

open Matrix TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

variable (n : ℕ) (a : ℝ)

/-- For a single constant signed level, the original compact Levi has
the full general-linear complex coordinate Hopf algebra. -/
theorem compactConstantLevelRestriction_bijective :
    Function.Bijective (compactLeviGeneralLinearRestriction n (fun _ ↦ a)) := by
  let H := coordinateHopfAlgebra ℂ n
  let g : Matrix.GeneralLinearGroup (Fin n) H := pointToGeneralLinear n (toConv (AlgHom.id ℂ H))
  have hg : g.val = genericMatrix ℂ n := by ext i j; rfl
  have hc : Commute g.val (Matrix.diagonal (fun _ : Fin n ↦ algebraMap ℝ H a)) := by
    apply (commute_iff_eq _ _).mpr
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  let f := compactLeviGeneralLinearRestriction n (fun _ ↦ a)
  let e := compactLeviComplexCoordinateEval n (fun _ ↦ a) g hc
  have he : e.comp f.toAlgHom = AlgHom.id ℂ H := by
    apply coordinateHopfAlgebra_algHom_ext ℂ n
    intro i j
    have hm := compactLeviComplexCoordinateEval_upperBlock n (fun _ ↦ a) g hc
    rw [← compactLeviGeneralLinearRestriction_matrix, hg] at hm
    exact congrArg (fun M : Matrix (Fin n) (Fin n) H ↦ M i j) hm
  refine ⟨?_, compactLeviGeneralLinearRestriction_surjective n (fun _ ↦ a)⟩
  intro x y h
  have h' := congrArg e h
  change (e.comp f.toAlgHom) x = (e.comp f.toAlgHom) y at h'
  rw [he] at h'
  exact h'

def compactConstantLevelGeneralLinearEquiv :
    coordinateHopfAlgebra ℂ n ≃ₐc[ℂ] (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (fun _ ↦ a)) :=
  BialgEquiv.ofBijective (compactLeviGeneralLinearRestriction n (fun _ ↦ a))
    (compactConstantLevelRestriction_bijective n a)

/-- Identification with the already-constructed full original compact
group, preserving its actual Hopf algebra and not only its points. -/
def compactConstantLevelOriginalEquiv :
    (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) ≃ₐc[ℂ]
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (fun _ ↦ a)) :=
  (compactGeneralLinearHopfEquiv n).symm.trans (compactConstantLevelGeneralLinearEquiv n a)

end ClassicalFPP.SectionFour

