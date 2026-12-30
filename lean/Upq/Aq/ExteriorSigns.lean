import Upq.Aq.ExteriorCap
import Upq.ReflectedFirst
import Upq.Aq.Bands

/-! # The reverse sign on exterior tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace

namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}

namespace Order
variable {x y : (L.carried (d+1)).V}

theorem link_pair (A : Order n) (hl : L.Rational)
    (hx : L.contragredient.Signed (d := d+1) (-1) x)
    (hy : L.contragredient.Signed (d := d+1) (-1) y) (i : Fin (d+1)) (z : ℝ) :
    ⟪L.link i (A.position L.contragredient i z x),A.H (L.carried (d+1)) y⟫_ℂ =
    ⟪L.link 0 (A.position L.contragredient 0 z x),A.H (L.carried (d+1)) y⟫_ℂ := by
  by_cases he : i = 0
  · subst i; rfl
  have h := L.link_shuffle (swap 0 i) 0 (A.position L.contragredient 0 z x)
  rw [A.position_shuffle,swap_apply_left,hx.negated (Ne.symm he),map_neg,map_neg] at h
  rw [← neg_eq_iff_eq_neg.mpr h,inner_neg_left,shuffle_adjoint,swap_inv,
    ← shuffle_H hl.contragredient,hy.negated (Ne.symm he),map_neg,inner_neg_right,neg_neg]

theorem cap_sign (ha : A.Presents D) (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
    (hl : L.Rational) (hx : x ∈ (L.carried (d+1)).weight A.γ)
    (hs : L.contragredient.Signed (d := d+1) (-1) x) :
    0 ≤ (⟪∑ i : Fin (d+1), L.link i (A.position L.contragredient i (a-d) x),
      A.H (L.carried (d+1)) (A.fused L.contragredient a (-1) (d+1) x)⟫_ℂ).re := by
  have hy := fused_symmetry ha hl.contragredient hp ht (.inr rfl) hx hs
  have hw : A.contractedExterior L d a x ∈ (L.power d).weight A.γ :=
    map_weight _ (L.pairCap_equiv d) (A.P_weight (hl.contragredient.power _) _ hx)
  rw [sum_inner,Complex.re_sum]
  refine sum_nonneg fun i _ ↦ ?_
  rw [link_pair A hl hs hy,exterior_contracted_pair ha hp ht hl hx hs,← inner_conj_symm,Complex.conj_re]
  exact lemma74 ha hl hp ht (.inr rfl) hw (A.contractedExterior_alt a hs)

namespace Shift
variable {S : Shift A B a d} {v : L.Bundle} {x : (L.contragredient.source d).V}

theorem Linked.bend (ha : A.Presents D) (hb : B.Presents R)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
    (hl : L.Rational) (h : S.Linked L.contragredient x v) (t z : ℝ)
    (he : 1 - n - z = (a:ℝ) + t) :
    S.Linked L.contragredient (A.bentStep L a d t x) (((t:ℂ)+d) • B.Q L z v) := by
  have hv : L.twiceDual.Rational := hl.contragredient.contragredient
  have h₁ : S.Linked L.twiceDual.defining (L.putCup d x) (L.contragredient.cup v) :=
    h.map hl.contragredient hv.defining L.contragredient.cup L.contragredient.cup_eqv
  have h₂ := h₁.advance ha hb hp ht hv t
  have h₃ := h₂.map hv.defining hl.contragredient L.bendOut L.bendOut_eqv
  rw [map_smul] at h₃
  rw [B.Q_as_bend hl h.target.weight,he]
  exact h₃

theorem Linked.last_nonnegative (ha : A.Presents D)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
    (hl : L.Rational) (h : S.Linked L.contragredient x v) :
    0 ≤ (⟪A.bentStep L a d (1-d) x,form A L.contragredient a d x⟫_ℂ).re := by
  cases d with
  | zero => rw [bent_expand]; simp
  | succ d =>
    rw [L.carry_pair hl,Nat.cast_succ,show (1:ℝ) - (d+1) = -(d:ℝ) by ring,bent_last]
    exact cap_sign ha hp ht (hl.twist (-1)) (carry_weight h.source.weight) (carry_signed h.signed)

end Shift
end Order

section
/-! ## Returning to the dual polynomial sign after a shift -/

open Opposition
namespace Order

theorem Q_generated_sign (ha : A.Presents D) (hl : L.Rational)
    (h : ∀ x, A.Generated L.contragredient x → 0 ≤ (⟪A.H L.contragredient (A.Q L z x),x⟫_ℂ).re) :
    A.reflected.PolyNonnegative L.reflected z := by
  intro w hw
  have hx := L.back_weight A hw
  obtain ⟨y,hy,he⟩ := generated_image ha hl.contragredient hx
  have hp := Q_radical ha hl (Submodule.sub_mem _ hy.weight hx)
    (by rw [map_sub,he,sub_self]) z
  rw [map_sub,map_sub,sub_eq_zero] at hp
  have eq := L.reverseAux_inner (A.H L.contragredient (A.Q L z (L.backAux w))) (L.backAux w)
  rw [← L.reverseAux_H hl A (A.Q_weight hl hx _),← reflected_P,reverse_back] at eq
  rw [eq,← hp,Q_hermitian ha hl hy.weight hx,← hp,← Q_hermitian ha hl hy.weight hy.weight]
  exact h y hy

namespace Shift

variable (S : Shift A B a d) (ha : A.Presents D) (hb : B.Presents R)
    (hp : positive D) (ht : polynomial D a)
include S ha hb hp ht

theorem reverse_comparison (hl : L.Rational) (he : 1 - n - z = (a:ℝ) + t)
    {x : (L.contragredient.source d).V} {v : L.Bundle} {c : ℝ}
    (h : S.Linked L.contragredient x v)
    (hh : ∀ y w, S.Linked L.contragredient y w →
      ⟪form A L.contragredient a d y,x⟫_ℂ = (c:ℂ) * ⟪B.H L.contragredient w,v⟫_ℂ) :
    ⟪A.bentStep L a d t x,form A L.contragredient a d x⟫_ℂ =
      (c:ℂ) * (((t:ℂ)+d) * ⟪B.H L.contragredient (B.Q L z v),v⟫_ℂ) := by
  have hj := h.bend ha hb hp ht hl t z he
  have hu := fused_hermitian (d := d) ha (hl.contragredient.twist (-1)) hp ht (.inr rfl)
    hj.source.weight h.source.weight hj.signed h.signed
  rw [← form_apply,← form_apply,hh _ _ hj,map_smul,inner_smul_left,map_add,Complex.conj_ofReal,
    map_natCast] at hu
  exact hu.symm

theorem dual_sign (hl : L.Rational) (he : 1 - n - z = (a:ℝ) + t)
    (hne : t + d ≠ 0)
    (h : ∀ (x : (L.contragredient.source d).V) (v : L.Bundle), S.Linked L.contragredient x v →
      0 ≤ (t+d) * (⟪A.bentStep L a d t x,form A L.contragredient a d x⟫_ℂ).re) :
    B.reflected.PolyNonnegative L.reflected z := by
  obtain ⟨c,hc,hg⟩ := S.comparison_generated ha hb hp ht
  apply Q_generated_sign hb hl
  intro v hv
  obtain ⟨x,hx,hh⟩ := hg _ hv
  have hu := h x v hx
  rw [S.reverse_comparison ha hb hp ht hl he hx hh,Complex.re_ofReal_mul,
    ← show ((t+(d:ℝ):ℝ):ℂ) = (t:ℂ)+d by simp,Complex.re_ofReal_mul,
    mul_left_comm _ c,← mul_assoc (t+d) (t+d),← sq] at hu
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hu hc) (sq_pos_of_ne_zero hne)

theorem last_sign (hl : L.Rational) :
    B.reflected.PolyNonnegative L (-(a+n-d:ℤ)) := by
  obtain ⟨M,hm,rfl⟩ := L.reflect_surj hl
  apply S.dual_sign ha hb hp ht hm (t := 1-d) (by push_cast; ring) (by ring_nf; norm_num)
  intro x v h
  rw [sub_add_cancel,one_mul]
  exact h.last_nonnegative ha hp ht hm

end Shift
end Order
end

end Upq.Angular

/-! ## The three exterior signs used by the induction on lists -/

namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}

open Opposition

theorem Chain.reflected (h : Chain D a R d) (b : ℤ)
    (hs : ∀ {m : ℕ} {A B : Order m}, A.Presents D → B.Presents R → Order.Shift A B a d →
      ∀ L : Space m, L.Rational → B.reflected.PolyNonnegative L b) :
    polynomial (dual R) b := by
  intro m C hc L hl
  have hr := hc.reflect
  rw [dual_dual] at hr
  obtain ⟨A,B,ha,hb,⟨π,hπ⟩,⟨H⟩⟩ := h.align_target hr
  obtain ⟨S⟩ := H.shift ha hb
  obtain ⟨σ,hσ⟩ := Order.reflect_relabel hπ
  rw [C.reflected_twice] at hσ
  exact hσ.poly hl (hs ha hb S L hl)

/-- Lemma 27.1, including the case of exterior degree zero. -/
theorem Chain.reverse_sign (h : Chain D a R d) (hp : positive D) (ht : polynomial D a) :
    polynomial (dual R) (-(stopLabel D a d)) := by
  apply h.reflected
  intro m A B ha hb S L hl
  rw [stopLabel,A.card _ ha,Int.cast_neg]
  exact S.last_sign ha hb hp ht hl

end Upq.Angular

namespace Upq.Aq
open Angular

theorem exterior_signs : ExteriorSigns := by
  intro D R a b hp ht _ h
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨h₁,h₂⟩ := hd.signs hp ht
  refine ⟨h₁,h₂,?_⟩
  rw [show b + 1 = stopLabel D a d by omega]
  exact hd.reverse_sign hp ht

end Upq.Aq

end
