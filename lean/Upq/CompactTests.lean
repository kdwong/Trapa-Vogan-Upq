import Upq.CompactRealization

/-! # Theorem 18.1 on the upper compact invariants -/

namespace Upq.Datum

/-- For a module in the range of Section 5, the compact tests exclude
a negative square on every isotypic component fixed by the first factor. -/
theorem compact_positive
    (lists : ∀ R, Angular.Opposition.tests R → Angular.Opposition.positive R)
    (D : Datum) (hz : D.InRange) (ht : D.CompactTests)
    (ν : D.Weight) (hν : D.UpperFixed ν) : ¬ D.G.NegativeAt D.X D.H ν := by
  obtain ⟨L,hfirst,hpositive⟩ := D.compact_realization hz
  have hL : Angular.Opposition.positive L := lists L (hfirst ht)
  exact (D.G.nonnegative_iff D.X D.H ν).mp (hpositive hL ν hν)

end Upq.Datum
