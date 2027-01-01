import Upq.Aq.AxialOrder
import Upq.Aq.RealFibre
import Upq.Aq.ScalarTwist

/-! # Order of the weights for evaluation of the centre -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

namespace Axial
variable (a : Axial p q h) (σ : Perm (Fin q))

def row (x : AllSlots q h → ℤ) := x ∘ (a.order σ).symm

theorem row_entries (x : AllSlots q h → ℤ) :
    (List.ofFn (a.row σ x) : Multiset ℤ) = enum x := by
  rw [← enum_ofFn]
  exact enum_comp _ _

theorem row_diagonal (x : AllSlots q h → ℤ) (i : AllSlots q h) :
    Central.highest (p+q) (a.row σ x) (a.order σ i) = (raw p σ x i : ℂ) := by
  rw [Central.highest_eq,row,Function.comp_apply,Equiv.symm_apply_apply,raw,Pi.sub_apply]
  change (x i:ℂ) + 1 - ((p+q : ℕ):ℂ) + (a.place σ i).val = _
  rcases i with (i|i)|i <;> simp only [place,offset]
  · have := i.isLt
    rw [Nat.cast_sub (by omega : (σ.symm i).val ≤ p+q-1),Nat.cast_sub (by omega : 1 ≤ p+q)]
    push_cast; ring
  all_goals push_cast; ring

end Axial


end Upq.Aq.Pf.Isotropic
end
