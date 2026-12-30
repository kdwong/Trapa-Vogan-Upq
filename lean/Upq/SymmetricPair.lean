import Upq.PairCrossing

/-! # Contraction and insertion on symmetric powers -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space

theorem Signed.invariant {q : (L.power d).V} (hs : L.Signed (d := d) 1 q) (σ : Perm (Fin d)) :
    L.shuffle σ q = q := by
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul τ i j h ih =>
    rw [← shuffle_product,ih]
    simpa only [Complex.ofReal_one,one_smul] using hs i j h

variable (L)

def removePair (d : ℕ) : (L.carried (d+1)).V →ₗ[ℂ] (L.power d).V :=
  (↑(d+1:ℕ):ℂ) • L.pairCap d

def symCup (d : ℕ) : (L.power d).V →ₗ[ℂ] (L.carried (d+1)).V :=
  (↑(d+1:ℕ):ℂ)⁻¹ • (L.contragredient.transferSum d ∘ₗ L.pairCup d)

theorem remove_insert (p : (L.power d).V) :
    L.removePair d (L.symCup d p) = ((n:ℂ)+d) • p := by
  rw [removePair,symCup,LinearMap.smul_apply,LinearMap.smul_apply,comp_apply,
    map_smul,smul_inv_smul₀ (by exact_mod_cast Nat.succ_ne_zero d),
    transferSum_apply,map_add,pairCap_Cup,map_sum,add_smul]
  simp only [L.cap_crossing p,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

theorem insert_remove {q : (L.carried (d+1)).V} (hs : L.contragredient.Signed (d := d+1) 1 q) :
    L.symCup d (L.removePair d q) = ∑ i : Fin (d+1), L.link i q := by
  rw [removePair,symCup,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero d),comp_apply,pairCup_Cap,
    transferSum_apply,Fin.sum_univ_succ]
  apply congrArg (L.link 0 q + ·)
  exact sum_congr rfl fun i _ ↦ by rw [link_shuffle,swap_apply_left,hs.invariant]

theorem symCup_inner (p : (L.power d).V) {q : (L.carried (d+1)).V}
    (hs : L.contragredient.Signed (d := d+1) 1 q) :
    ⟪L.symCup d p,q⟫_ℂ = ⟪p,L.pairCap d q⟫_ℂ := by
  rw [symCup,LinearMap.smul_apply,comp_apply,transferSum_apply,inner_smul_left,
    inner_add_left,sum_inner]
  have he (i : Fin d) : ⟪L.contragredient.shuffle (swap 0 i.succ) (L.pairCup d p),q⟫_ℂ =
      ⟪L.pairCup d p,q⟫_ℂ := by rw [shuffle_adjoint,hs.invariant]
  simp only [he,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
    smul_eq_mul,map_inv₀,map_natCast]
  rw [Nat.cast_succ,← one_add_mul,add_comm 1,inv_mul_cancel_left₀ (by
    exact_mod_cast Nat.succ_ne_zero d),pairCup_inner]

end Space
end Upq.Angular
