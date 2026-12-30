import Upq.ConcreteCriterion
import Upq.ExtremeTests

/-! # The first-signature criterion for lists -/

namespace Upq.Angular

/-- Theorem 18.1 on the compact multiplicity spaces, before dividing by the radical. -/
theorem list_criterion : ∀ D, Opposition.tests D → Opposition.positive D :=
  Opposition.criterion Opposition.delete_tests

end Upq.Angular
