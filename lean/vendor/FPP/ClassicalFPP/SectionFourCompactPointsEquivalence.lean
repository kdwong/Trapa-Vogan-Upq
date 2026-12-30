import ClassicalFPP.SectionFourCompactCoordinateEquivalence

/-! The original rational defining representation realizes every complex
orthogonal symplectic matrix. -/

noncomputable section
open Matrix
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r

def compactComplexCoordinateEval {S : Type} [CommRing S] [Algebra ℂ S]
    (X : Matrix Idx Idx S) (hX : X ∈ Matrix.symplecticGroup (Fin r) S)
    (hO : X.transpose * X = 1) : A →ₐ[ℂ] S :=
  AlgHom.liftEquiv ℝ ℂ K S (compactCoordinateEval r X hX hO)

theorem compactComplexCoordinateEval_matrix {S : Type} [CommRing S] [Algebra ℂ S]
    (X : Matrix Idx Idx S) (hX : X ∈ Matrix.symplecticGroup (Fin r) S)
    (hO : X.transpose * X = 1) :
    (compactComplexDefiningMatrix r).map (compactComplexCoordinateEval r X hX hO) = X := by
  ext i j
  change compactComplexCoordinateEval r X hX hO
      ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix r i j) = _
  rw [compactComplexCoordinateEval, AlgHom.liftEquiv_tmul, one_smul]
  exact congrArg (fun M : Matrix Idx Idx S ↦ M i j)
    (compactCoordinateEval_matrix r X hX hO)

theorem compactSymplecticDefiningPoints_surjective :
    Function.Surjective (compactSymplecticDefiningPoints r) := by
  intro g
  let p := compactComplexCoordinateEval r g.val.val g.val.property
    ((mem_symplecticComplexCompact_iff g.val).mp g.property)
  refine ⟨WithConv.toConv p, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [compactSymplecticDefiningPoints_matrix]
  exact compactComplexCoordinateEval_matrix r _ _ _

/-- The point equivalence is induced by the actual constructed rational
defining representation over the real compact coordinate algebra. -/
def compactSymplecticDefiningPointsEquiv :
    WithConv (A →ₐ[ℂ] ℂ) ≃* symplecticComplexCompact (I := Fin r) :=
  MulEquiv.ofBijective (compactSymplecticDefiningPoints r)
    ⟨compactSymplecticDefiningPoints_injective r, compactSymplecticDefiningPoints_surjective r⟩

end ClassicalFPP.SectionFour
