import Upq.RadialBlocks
import Upq.LowerEndpoints
import Upq.TriangleWeights

/-! # Coordinates on the defining auxiliary weight space -/

noncomputable section
open LinearMap Finset
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {A : Order n}

namespace Order
abbrev coeff (A : Order n) (L : Space n) := L.defining.weight A.γ

def coord (A : Order n) (L : Space n) (i : Fin n) : Module.End ℂ (A.coeff L) :=
  (L.insertAt i ∘ₗ L.component i).restrict fun _ hx ↦
    Order.insert_mem (L := L) ((L.defining_weight _ _).mp hx i)

theorem coord_val (i : Fin n) (x : A.coeff L) :
    (A.coord L i x).val = L.insertAt i (L.component i x.val) := rfl

theorem coord_component (i j : Fin n) (x : A.coeff L) :
    L.component j (A.coord L i x).val = if i = j then L.component i x.val else 0 :=
  L.insert_apply _ _ _

theorem coordinates (A : Order n) (L : Space n) : Resolution (A.coord L) where
  total x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact L.decompose x.val
  disjoint := by
    intro i j h x
    apply Subtype.ext
    rw [coord_val,coord_component,if_neg h.symm,map_zero]
    rfl

def topFactor (A : Order n) (hl : L.Rational) (c : ℤ) : Module.End ℂ (A.coeff L) :=
  (A.T L (1+c/2:ℝ)).restrict (fun _ hx ↦ A.T_weight hl _ hx)

def botFactor (A : Order n) (hl : L.Rational) (c : ℤ) : Module.End ℂ (A.coeff L) :=
  -(A.U L (1+c/2:ℝ)).restrict (fun _ hx ↦ A.U_weight hl _ hx)

theorem top_val (hl : L.Rational) (c : ℤ) (x : A.coeff L) :
    (A.topFactor hl c x).val = ((1+(c:ℝ)/2:ℝ):ℂ) • x.val - A.above L x.val := rfl

theorem bot_val (hl : L.Rational) (c : ℤ) (x : A.coeff L) :
    (A.botFactor hl c x).val = A.below L x.val - ((1+(c:ℝ)/2:ℝ):ℂ) • x.val :=
  neg_sub _ _

theorem factor_difference (A : Order n) (hl : L.Rational) (c : ℤ) :
    A.topFactor hl c = A.botFactor hl c + (A.weightCasimir hl c + 1) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have h := A.linear_coefficient L x.val x.property
  rw [LinearMap.add_apply] at h
  rw [top_val,LinearMap.add_apply,LinearMap.add_apply,Submodule.coe_add,bot_val]
  change _ = _ + (L.K c x.val + x.val)
  rw [Space.K_apply,← sub_eq_of_eq_add' h]
  push_cast
  module

end Order
end Upq.Angular
