import ClassicalFPP.OrdinaryNormalizedData

/-! The continuous character of a normalized ordinary induction. -/
noncomputable section
open Langlands.HarishChandra ClassicalFPP.SectionFour
open CategoryTheory
open scoped TensorProduct
set_option maxHeartbeats 700000
set_option maxRecDepth 2048

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

/-- The continuous parameter is an actual character on the ordinary real
parabolic. Its differential is evaluation on the specified surjective
split-Cartan projection; its compact restriction is trivial. -/
structure SplitData {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (a : Type u) [AddCommGroup a] [Module ℂ a] where
  projection : N.parabolicData.parabolic →ₗ[ℂ] a
  projection_surjective : Function.Surjective projection
  character : Module.Dual ℂ a → PairCharacter N.parabolicData.parabolicPair
  compact_trivial : ∀ ν, ((character ν).value : B) = 1
  differential : ∀ ν x, (character ν).differential x = ν (projection x)


end ClassicalFPP.OrdinaryInduction
