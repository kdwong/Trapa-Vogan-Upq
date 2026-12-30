import Upq.DualLiftTail
import Upq.SymmetricPair

/-! # Contraction and removal of an uncontracted position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space

theorem Signed.component {w : (L.power (d+1)).V} (hs : L.Signed (d := d+1) 1 w) (i : Fin n) :
    L.Signed (d := d) 1 ((L.power d).component i w) := by
  intro j k _
  rw [Complex.ofReal_one,one_smul]
  apply L.entries_ext
  intro a
  rw [entry_shuffle,← entry_cons,← entry_cons,← cons_swap,← entry_shuffle,hs.invariant]

theorem Signed.slice {q : (L.carried d).V} (hs : L.contragredient.Signed (d := d) 1 q)
    (i : Fin n) : L.Signed (d := d) 1 (L.dualSlice d i q) := by
  intro j k _
  rw [Complex.ofReal_one,one_smul,dualSlice,comp_apply,← tensor_component (L := L.power d),
    ← outer_permute,hs.invariant]

theorem cap_component {q : (L.carried (d+2)).V}
    (hs : L.contragredient.Signed (d := d+2) 1 q) (i : Fin n) :
    (L.power d).component i (L.pairCap (d+1) q) =
    L.pairCap d ((L.carried (d+1)).component i q) := by
  rw [cap_peel,cap_peel,peel_next,hs.invariant,tensor_component]

theorem Signed.transfer {q : (L.power (d+1)).V} (hs : L.Signed (d := d+1) 1 q) :
    L.transferSum d q = (↑(d+1:ℕ):ℂ) • q := by
  rw [transferSum_apply]
  simp only [hs.invariant,sum_const,card_univ,Fintype.card_fin,Nat.cast_succ,add_smul,
    Nat.cast_smul_eq_nsmul,one_smul]
  exact add_comm _ _

end Space
end Upq.Angular
