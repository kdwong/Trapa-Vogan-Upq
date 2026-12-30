import Upq.DetMixedShift
import Upq.NoHead

/-! # Exclusion of the entire first block on the generated image -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace DetOrder
variable (Y : DetOrder A B g a b)
variable {x : M.paired.V} {z h : ℝ}
variable (X : SignedMap A Y.σ Y.u Y.v) (hm : M.Rational) (hx : A.Generated M.paired x)
include hm hx X

theorem generated_old :
    Y.S.oldIndex M (X.f M.paired (A.QQ M (a+1) x)) := by
  have hv := hm.contragredient.defining
  have hu := hm.defining.contragredient
  have hx' := Generated.natural hv hu M.trade M.trade_equiv hx
  have he : M.trade (X.f M.paired (A.QQ M (a+1) x)) =
      (A.reorder Y.σ).coOriented M.defining Y.u Y.v (a+1)
      (X.f M.defining.contragredient (M.trade x)) := by
    rw [← X.natural hv hu M.trade M.trade_equiv,QQ_apply,trade_twice,
      X.dual Y.endpoints hm.defining hx'.weight]
  intro i k
  change M.component k (M.defining.component (Y.S.head i)
    (M.trade (X.f M.paired (A.QQ M (a+1) x)))) = 0
  rw [he,Y.no_head hm.defining (X.weight hu _ hx'.weight)
    (X.generated_highest Y.endpoints Y.successive Y.ordered hx'),map_zero]

theorem coupled_highest (h : ℝ) (t : ℝ) :
    (A.reorder Y.σ).blockHighest g M.paired (coupling M h (X.f M.paired (A.QQ M t x))) := by
  have hv := hm.contragredient.defining
  rw [← X.natural hv hv _ (coupling_eqv (L := M) h)]
  exact X.generated_highest Y.endpoints Y.successive Y.ordered
    (Generated.couple hm (Generated.QQ hm hx _) _)

end DetOrder
end Upq.Angular.Order
