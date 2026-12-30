import ClassicalFPP.RootGradedLeviProjection

noncomputable section
set_option maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  (H : LieSubalgebra ℂ L) [LieRing.IsNilpotent H] (H₀ : H)

theorem nonnegativeRootLeviProjection_left
    (z : zeroRealRootSubalgebra H H₀) :
    nonnegativeRootLeviProjection H H₀
      ⟨(z : L), zeroRealRootSubalgebra_le_nonnegative H H₀ z.property⟩ = z := by
  change zeroRealRootProjection H H₀ (z : L) = z
  exact zeroRealRootProjection_left H H₀ z

theorem nonnegativeRootLeviProjection_kernel
    (x : nonnegativeRootSubalgebra H H₀) :
    nonnegativeRootLeviProjection H H₀ x = 0 ↔
      (x : L) ∈ positiveRootSubalgebra H H₀ := by
  change zeroRealRootProjection H H₀ (x : L) = 0 ↔
    (x : L) ∈ positiveRootSubalgebra H H₀
  constructor
  · intro hx0
    obtain ⟨z, u, hx⟩ := nonnegativeRootSubalgebra_exists_split H H₀ x
    have hz : z = 0 := (zeroRealRootProjection_split H H₀ _ z u hx).symm.trans hx0
    have he : (x : L) = (u : L) := by
      simpa only [hz, ZeroMemClass.coe_zero, zero_add] using hx
    exact he.symm ▸ u.property
  · intro hx
    exact zeroRealRootProjection_positive H H₀ ⟨(x : L), hx⟩

end ClassicalFPP
