import Upq.PartialPair

/-! # The partial contractions commute with the compact subgroup -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace Space
variable (M) (e : Fin n → Fin m)
variable {e} (he : Function.Injective e)
include he

theorem restrictBundle_eqv (p q : Fin n) (w : M.Bundle) :
    (M.subrank e).defining.E p q (M.restrictBundle e w) =
    M.restrictBundle e (M.defining.E (e p) (e q) w) := by
  apply (M.subrank e).bundle_ext
  intro i
  rw [defining_apply,restrictBundle_apply,restrictBundle_apply,restrictBundle_apply,
    defining_apply]
  simp only [he.eq_iff]

theorem subCup_eqv (p q : Fin n) (v : M.V) :
    (M.contragredient.subrank e).defining.E p q (M.subCup e v) =
    M.subCup e ((M.subrank e).E p q v) := by
  rw [← restrict_cup,← restrict_cup,M.contragredient.restrictBundle_eqv he,M.cup_eqv]

variable {M} (hm : M.Rational)
include hm

theorem subCap_eqv (p q : Fin n) (w : (M.contragredient.subrank e).Bundle) :
    (M.subrank e).E p q (M.subCap e w) =
    M.subCap e ((M.contragredient.subrank e).defining.E p q w) := by
  apply ext_inner_left ℂ
  intro v
  erw [← (hm.subrank he).hermitian,← M.subCup_inner e,← M.subCup_inner e,
    ← (hm.contragredient.subrank he).defining.hermitian,M.subCup_eqv he]

theorem subCap_H (B : Order n) (w : (M.contragredient.subrank e).Bundle) :
    B.H (M.subrank e) (M.subCap e w) =
    M.subCap e (B.H (M.contragredient.subrank e).defining w) :=
  opposition_map (hm.contragredient.subrank he).defining (hm.subrank he)
    _ (subCap_eqv he hm) _ _

theorem subCup_H (B : Order n) (v : M.V) :
    B.H (M.contragredient.subrank e).defining (M.subCup e v) =
    M.subCup e (B.H (M.subrank e) v) :=
  opposition_map (hm.subrank he) (hm.contragredient.subrank he).defining
    _ (M.subCup_eqv he) _ _

end Space
end Upq.Angular
