import Upq.PrincipalSeries

/-! # Application of the compact picture to the given irreducible module -/

namespace Upq.Datum

theorem compact_realization (D : Datum) (hz : D.InRange) :
    ∃ L : Angular.Rows, (D.CompactTests → Angular.Opposition.tests L) ∧
      (Angular.Opposition.positive L → ∀ ν : D.Weight, D.UpperFixed ν →
        D.G.NonnegativeAt D.X D.H ν) := by
  obtain ⟨L,γ,ν,he,enc,hcmp⟩ := D.principal_series hz
  exact ⟨L,hcmp.tests enc he,hcmp.nonnegative enc⟩

end Upq.Datum
