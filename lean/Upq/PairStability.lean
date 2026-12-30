import Upq.SymmetricPair
import Upq.MixedPower

/-! # Symmetric weight spaces for contraction and insertion -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

theorem pairCap_swap (q : (L.carried (d+1)).V) (i j : Fin d) :
    L.pairCap d (L.contragredient.shuffle (swap i.succ j.succ) q) =
    L.shuffle (swap i j) (L.pairCap d q) := by
  rw [cap_peel,cap_peel,peel_swap]

theorem pairCup_swap (p : (L.power d).V) (i j : Fin d) :
    L.contragredient.shuffle (swap i.succ j.succ) (L.pairCup d p) =
    L.pairCup d (L.shuffle (swap i j) p) := by
  apply ext_inner_right ℂ
  intro q
  rw [shuffle_adjoint,swap_inv,pairCup_inner,pairCap_swap,pairCup_inner,shuffle_adjoint,swap_inv]

theorem cap_mem {q : (L.carried (d+1)).V} (hq : q ∈ L.contragredient.symWeight (d+1) γ) :
    L.pairCap d q ∈ L.symWeight d γ := by
  refine ⟨map_weight _ (L.pairCap_equiv _) hq.1,fun i j _ ↦ ?_⟩
  rw [Complex.ofReal_one,one_smul,← pairCap_swap,hq.2.invariant]

theorem remove_mem {q : (L.carried (d+1)).V} (hq : q ∈ L.contragredient.symWeight (d+1) γ) :
    L.removePair d q ∈ L.symWeight d γ :=
  Submodule.smul_mem _ _ (L.cap_mem hq)

theorem cup_mem {p : (L.power d).V} (hp : p ∈ L.symWeight d γ) :
    L.pairCup d p ∈ L.contragredient.tailWeight d γ := by
  refine ⟨map_weight _ (L.pairCup_equiv _) hp.1,fun i j _ ↦ ?_⟩
  rw [pairCup_swap,hp.2.invariant]

end Space
namespace Order

theorem transfer_general (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D b) {w : (L.power (d+1)).V} (hw : w ∈ L.tailWeight d A.γ) :
    L.transferSum d w ∈ L.symWeight (d+1) A.γ := by
  let v : (L.power (d+1)).weight A.γ := ⟨w,hw.1⟩
  have hv : v ∈ Hermitian.Fusion.Fixed (Hermitian.Fusion.tail (L.signedSwap A.γ 1)) :=
    tail_fixed.mpr hw
  have he : L.transferSum d w = (Hermitian.Fusion.symmetrize (L.signedSwap A.γ 1) v).val :=
    (transfer_val v).symm
  rw [he]
  refine ⟨Subtype.property _,fun i j hij ↦ ?_⟩
  have h := fusion hl ha hp hb (Or.inl rfl) d
  have e := congrArg Subtype.val (h.symmetrize_fixed hv i j hij)
  rw [signed_val] at e
  exact e

theorem symCup_mem (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D b) {p : (L.power d).V} (hw : p ∈ L.symWeight d A.γ) :
    L.symCup d p ∈ L.contragredient.symWeight (d+1) A.γ := by
  rw [symCup,LinearMap.smul_apply,comp_apply]
  exact Submodule.smul_mem _ _ (transfer_general ha hl.contragredient hp hb (L.cup_mem hw))

end Order
end Upq.Angular
