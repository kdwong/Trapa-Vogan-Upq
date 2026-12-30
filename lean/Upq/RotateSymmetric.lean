import Upq.SymmetricPair
import Upq.PeelProduct
import Upq.LinkSymmetry

/-! # Contraction of the symmetric product in its last position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order

theorem rotate_positive (A : Order n) (L : Space n) (z : ℝ) (x : (L.power (d+1)).V) :
    L.shuffle (finRotate (d+1)) (A.fused L z 1 (d+1) x) =
    A.shorter L z d (A.P (L.power d) (z+d) (L.shuffle (finRotate (d+1)) x)) := by
  rw [fused,permute_positions,List.ofFn_succ',List.concat_eq_append,List.prod_append,
    List.prod_singleton,Module.End.mul_apply,finRotate_last,position_first]
  simp only [shorter,Fin.finRotate_castSucc,Fin.val_castSucc,Fin.val_last,one_mul]

theorem cap_later (A : Order n) (L : Space n) (z : ℝ) (x : (L.carried (d+1)).V) :
    L.pairCap d (A.shorter L.contragredient z d x) =
    A.fused L z 1 d (L.pairCap d x) := by
  rw [cap_peel,cap_peel]
  exact L.contragredient.peel_shorter L.cap L.cap_eqv A z x

theorem cap_fused (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D b)
    {q : (L.carried (d+1)).V} (hq : q ∈ L.contragredient.symWeight (d+1) A.γ) :
    L.pairCap d (A.fused L.contragredient b 1 (d+1) q) =
    A.fused L b 1 d (L.pairCap d (A.P (L.carried d) (b+d) q)) := by
  have e := A.rotate_positive L.contragredient b q
  rw [(positive_fused_mem hl.contragredient ha hp hb hq).2.invariant,hq.2.invariant] at e
  rw [e,cap_later]

end Order
end Upq.Angular
