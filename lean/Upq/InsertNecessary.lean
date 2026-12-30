import Upq.FirstAdjoining
import Upq.DistantHead
import Upq.ExtremeMove
import Upq.AuxiliaryTypes

/-! # Necessity in Proposition 9.2 -/

namespace Upq.Angular.Opposition
open Multiset
variable {D : Rows} {x : Row} {mixed : Rows → ℤ → ℤ → ℕ → Prop}

theorem insert_necessary
    (he : Extreme x D) (hp : positive D) (hq : positive (x ::ₘ D)) :
    polynomial D (x.v+1) := by
  intro n A ha U hu
  apply Order.poly_of_simple hu
  intro L δ hl
  obtain ⟨z,k,M,hz,hk,hm,⟨F⟩⟩ := distant_head x ha hl
  have hq' : positive (z ::ₘ D) := (extreme_iff he hz.fixed hz.bigger.le).mp hq
  have h := (Order.first_adjoining ha hz.leading.atMost hk F hl hm hz.leading.extreme hp).mp
    (hq' _ hk _ hm.rational.defining)
  simpa only [Int.cast_add,Int.cast_one,hz.fixed] using h

def StrictInsertion : Prop :=
  ∀ {y : Row} {R : Rows}, Strict y R → (∀ w ∈ R, w.diameter < y.diameter) →
    positive R → polynomial R (y.v+1) → positive (y ::ₘ R)

theorem insert_of_sufficiency (suff : StrictInsertion) :
    (signs mixed).Insert := by
  intro x D he hp
  refine ⟨insert_necessary he hp,?_⟩
  intro ht
  obtain ⟨z,hz,_⟩ := enlarge x D 0
  refine (extreme_iff he hz.fixed hz.bigger.le).mpr
    (suff hz.leading hz.radial hp ?_)
  rw [hz.fixed]
  exact ht

end Upq.Angular.Opposition
