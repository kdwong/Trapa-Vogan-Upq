import Upq.CartanConvergence
import Upq.Distance
import ClassicalFPP.SectionSixUnitaryGroups

/-! # Cartan integration for the real matrix group U(p,q) -/

noncomputable section
open ClassicalFPP MeasureTheory
namespace Upq.Cartan
variable {p q : ℕ}

/-- The group defined by g*Jg = J, with J in FPP coordinates. -/
abbrev RealGroup (p q : ℕ) :=
  ↥(SectionSix.starFormPreservingUnits (unitarySignatureMatrix p q))

instance measurableGroup (p q : ℕ) : MeasurableSpace (RealGroup p q) := borel _
instance borelGroup (p q : ℕ) : BorelSpace (RealGroup p q) := ⟨rfl⟩

instance countableGroup (p q : ℕ) : SecondCountableTopology (RealGroup p q) := by
  let _ : SecondCountableTopology (UnitaryMatrixLie p q) :=
    inferInstanceAs (SecondCountableTopology (Fin (p+q) → Fin (p+q) → ℂ))
  let _ : SecondCountableTopology (UnitaryMatrixLie p q)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let _ : SecondCountableTopology (UnitaryMatrixLie p q)ˣ :=
    Units.isEmbedding_embedProduct.isInducing.secondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology

abbrev matrix (u : RealGroup p q) := (u.val : UnitaryMatrixLie p q)

/-- The compact subgroup is cut out by the positive definite form as well. -/
abbrev Rotation (p q : ℕ) := {u : RealGroup p q // star (matrix u) * matrix u = 1}

def direction (p q : ℕ) (t : Cartan (min p q)) (j : ℕ) : ℝ :=
  if h : j < min p q then t ⟨j,h⟩ else 0

def boost (p q : ℕ) (t : Cartan (min p q)) : Index p q → Index p q → ℂ
  | .inl i, .inl j => if i = j then Real.cosh (direction p q t i.val) else 0
  | .inr i, .inr j => if i = j then Real.cosh (direction p q t i.val) else 0
  | .inl i, .inr j => if i.val = j.val then Real.sinh (direction p q t i.val) else 0
  | .inr i, .inl j => if i.val = j.val then Real.sinh (direction p q t i.val) else 0

/-- Haar measure in polar coordinates. The compact factors have probability
one and the Cartan variables run over all Weyl chambers. -/
structure Polar (p q : ℕ) where
  a : Cartan (min p q) → RealGroup p q
  entry : ∀ t i j, matrix (a t) (finSumFinEquiv i) (finSumFinEquiv j) = boost p q t i j
  continuous : Continuous a
  haar : Measure (RealGroup p q)
  [left : haar.IsHaarMeasure]
  [right : haar.IsMulRightInvariant]
  [inverse : haar.IsInvInvariant]
  angular : Measure (Rotation p q)
  [prob : IsProbabilityMeasure angular]
  formula : MeasurePreserving
    (fun z : Cartan (min p q) × (Rotation p q × Rotation p q) ↦
      z.2.1.val * a z.1 * z.2.2.val)
    ((radial (min p q) (excess p q)).prod (angular.prod angular)) haar

attribute [instance] Polar.left Polar.right Polar.inverse Polar.prob

namespace Polar
variable (P : Polar p q)

theorem zero : P.a 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change matrix (P.a 0) = 1
  ext i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Index p q ≃ _).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Index p q ≃ _).surjective j
  rw [P.entry,Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]
  cases i <;> cases j <;> simp [boost,direction]

end Polar
end Upq.Cartan
end
