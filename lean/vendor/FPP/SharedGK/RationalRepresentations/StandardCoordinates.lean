import SharedGK.Modules.Basic
import SharedGK.Modules.GroupCoactions

noncomputable section
open Langlands.RealCoveringGroups
namespace ClassicalFPP
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
namespace ABPTV

variable {K : Type} [Group K] (H : HarishChandraPair K g)

/-- The canonical coordinates preserve the Lie algebra and coordinate ring. -/
abbrev standard : GKCoordinates H.group.Coord g := coordinates H

abbrev standardPresentation : (standard H).Presentation := canonicalPresentation H

end ABPTV
end ClassicalFPP
