import ClassicalFPP.SectionFourParabolicMatrixPositive
import Mathlib.Data.Finset.Sort

/-! Reindexing distinct real matrix heights into the standard lower triangular order. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- Distinct real heights admit an increasing enumeration by the same finite axes. -/
theorem exists_heightOrderPermutation {n : ℕ} (v : Fin n → ℝ) (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (v ∘ σ) := by
  let s := Finset.univ.image v
  have hcard : s.card = n := by
    rw [Finset.card_image_iff.mpr (fun i _ j _ hij ↦ hv hij)]
    simp
  let F : Fin n ≃ s := Equiv.ofBijective (fun i ↦ ⟨v i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    (by
      constructor
      · intro i j hij
        exact hv (congrArg Subtype.val hij)
      · intro y
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
        exact ⟨i, Subtype.ext hi⟩)
  let σ := (s.orderIsoOfFin hcard).toEquiv.trans F.symm
  have hs (i : Fin n) : v (σ i) = (s.orderIsoOfFin hcard i).val :=
    congrArg Subtype.val (F.apply_symm_apply _)
  refine ⟨σ, fun i j hij ↦ ?_⟩
  change v (σ i) < v (σ j)
  rw [hs, hs]
  exact (s.orderIsoOfFin hcard).strictMono hij

/-- Increasingly ordering the heights carries their positive matrix support
into the actual standard strictly lower triangular Lie subalgebra. -/
theorem matrixHeightPositive_reindex_lower {n : ℕ} (v : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hσ : StrictMono (v ∘ σ))
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ matrixHeightPositiveLie n v) :
    Matrix.reindexLieEquiv σ.symm A ∈ matrixLowerStrictLie n := by
  intro i j hij
  change A (σ i) (σ j) = 0
  exact hA (σ i) (σ j) (not_lt_of_ge (hσ.monotone hij))

end ClassicalFPP.SectionFour
