import Upq.Aq.EulerSum
import Upq.Aq.FilteredEuler

/-! # Finite length under extensions of inducing modules -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns}

namespace WeylTensor
variable (P : Parabolic G I) {X Y Z : Representations.{0} P.pair}

theorem euler_extension (i : Y ⟶ X) (f : X ⟶ Z)
    (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
    (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
    {A C : Virtual G} (ha : HasEuler P Y A) (hc : HasEuler P Z C) : HasEuler P X (A+C) :=
  induction_exact P.N i f hi hf he ha hc

end WeylTensor
end Upq.Aq.Pf
end
