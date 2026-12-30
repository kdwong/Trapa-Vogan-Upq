import Upq.LinkAction
import Upq.PositionOn
import Upq.ContractExchange

/-! # A contraction commutes with a polynomial in another position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

theorem link_apart (A : Order n) (i j : Fin (d+1)) (hij : i ≠ j)
    (t : ℝ) (v : (L.carried (d+1)).V) :
    L.link i (A.position L.contragredient j t v) =
    A.position L.contragredient j t (L.link i v) := by
  let σ := swap 0 j
  have hi : σ i ≠ 0 := (σ.injective.ne hij).trans_eq (show σ j = 0 from swap_apply_right _ _)
  apply (L.contragredient.permuteFactors σ).injective
  change L.contragredient.shuffle σ _ = L.contragredient.shuffle σ _
  rw [link_shuffle,Order.position_shuffle,Order.position_shuffle,link_shuffle,
    show σ j = 0 from swap_apply_right _ _,Order.position_first,Order.position_first]
  obtain ⟨k,hk⟩ := Fin.exists_succ_eq_of_ne_zero hi
  rw [← hk,link_succ,link_succ,tensor_polynomial _ (L.link_equiv k)]

def links (γ : Weight n) (i : Fin d) : Module.End ℂ ((L.carried d).weight γ) :=
  (L.link i).restrict (fun _ hv ↦ L.link_weight i hv)

theorem links_val (i : Fin d) (v : (L.carried d).weight γ) :
    (L.links γ i v).val = L.link i v.val := rfl

theorem contractions (hl : L.Rational) (A : Order n) (b : ℤ) (d : ℕ) :
    Hermitian.Fusion.Contractions (d := d+1) n (L.contragredient.signedSwap A.γ 1)
      (A.family hl.contragredient b 1) (L.links A.γ) where
  square i v := Subtype.ext (L.link_square i v.val)
  two i j hij v := by
    apply Subtype.ext
    rw [links_val,links_val,links_val,signed_val,Complex.ofReal_one,one_smul,link_twice _ i j hij]
  change i j k v := by
    apply Subtype.ext
    rw [signed_val,links_val,links_val,signed_val,Complex.ofReal_one,one_smul,one_smul,link_shuffle]
  apart i j hij s v := Subtype.ext (L.link_apart A i j hij _ v.val)

end Space
end Upq.Angular
