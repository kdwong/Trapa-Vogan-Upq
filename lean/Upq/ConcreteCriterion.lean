import Upq.LeastLength
import Upq.RestrictFaces
import Upq.Poles
import Upq.EqualCounts
import Upq.LowerCounts
import Upq.RemovePortion
import Upq.BelowPoint
import Upq.RestoreTests
import Upq.Outside
import Upq.DeleteExtreme
import Upq.FirstInsert
import Upq.InsertNecessary
import Upq.StrictInsertion
import Upq.LowerPoint
import Upq.Reinsert
import Upq.LastRow

/-! # The remaining implication for the compact opposition form -/

namespace Upq.Angular.Opposition

theorem criterion
    (delete : oneSigns.DeleteTests) :
    ∀ D, tests D → positive D :=
  SignPredicates.criterion_of_conflict (S := oneSigns)
    vacuous positive_tests restrict_polynomial faces auxiliary_face dual_positive
    dual_tests poles upper_bound upper_point move delete_extreme
    (insert_of_sufficiency strict_insertion) first_insert outside equal_counts delete remove_portion
    restore_tests below_point lower_point lower_counts last_row direct_contradiction

end Upq.Angular.Opposition
