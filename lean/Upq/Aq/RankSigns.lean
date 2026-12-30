import Upq.Aq.MixedSign

/-! # Matrix coefficients of the two transpositions in the exterior product -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Aq
open Angular Angular.Space
variable {p q d : ℕ} {C : Coeff q} {A : Order q} {L M : Space q} {t : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p q V}

section
open Order

theorem freeCup_equiv (L : Space q) (d : ℕ) :
    L.freeCup d ∈ (L.contragredient.source d).intertwiners (L.twiceDual.source (d+1)).E := by
  rintro ⟨i,j⟩ x
  symm
  rw [freeCup,comp_apply,comp_apply,L.twiceDual.restore_equiv]
  congr 1
  exact power_equiv (L := L.contragredient.minus) (M := L.tripleDual.minus)
    L.contragredient.cup (minus_equiv _ L.contragredient.cup_eqv) d i j x

theorem freeCap_equiv (L : Space q) (d : ℕ) :
    L.freeCap d ∈ (L.twiceDual.source (d+1)).intertwiners (L.contragredient.source d).E := by
  rintro ⟨i,j⟩ x
  symm
  rw [freeCap,comp_apply,comp_apply,← L.twiceDual.rotate_equiv]
  exact power_equiv (L := L.tripleDual.minus) (M := L.contragredient.minus)
    L.bendOut (minus_equiv _ L.bendOut_eqv) d i j _

theorem rMatrix_equiv (L : Space q) (d : ℕ) (z : ℝ) :
    rMatrix L d z ∈ (L.power (d+1)).intertwiners (L.power (d+1)).E :=
  fun ij x ↦ (Shift.r_equiv L d z ij.1 ij.2 x).symm

theorem rMatrix_adjoint (L : Space q) (d : ℕ) (z : ℝ) :
    adjoint (rMatrix L d z) = rMatrix L d z := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,rMatrix_apply,rMatrix_apply,swaps_apply,swaps_apply,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,sum_inner,inner_sum]
  simp only [map_sub,map_add,map_natCast,map_one,Complex.conj_ofReal]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by rw [shuffle_adjoint,swap_inv]

theorem rMatrix_elementary (L : Space q) (z : ℝ) (b : Fin q) (B : Indices d q) (v : L.V) :
    rMatrix L d z (L.elementary (Minor.head b B) v) =
    ((z:ℂ)+d-1) • L.elementary (Minor.head b B) v +
      ∑ k, L.elementary (Minor.head (B k) (Function.update B k b)) v := by
  rw [rMatrix_apply,swaps_apply]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [shuffle_elementary,swap_inv,Minor.head,cons_first_swap]

theorem freeCap_elementary (L : Space q) (B : Indices d q) (b : Fin q) (v : L.V) :
    adjoint (L.freeCap d) (L.contragredient.minus.elementary B (L.insertAt b v)) =
      ∑ a, L.twiceDual.minus.elementary (Minor.head a B)
        (L.contragredient.insertAt b (L.insertAt a v)) := by
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right,elementary_inner,insert_inner,freeCap_entry,sum_inner,inner_sum]
  apply sum_congr rfl
  intro i _
  rw [elementary_inner,insert_inner,insert_inner]

theorem freeCup_elementary (L : Space q) (B : Indices d q) (c b a : Fin q) (v : L.V) :
    adjoint (L.freeCup d) (L.twiceDual.minus.elementary (Minor.head c B)
        (L.contragredient.insertAt b (L.insertAt a v))) =
      if c = b then L.contragredient.minus.elementary B (L.insertAt a v) else 0 := by
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right,elementary_inner,insert_inner,insert_inner,Minor.head,freeCup_entry]
  split
  · rw [elementary_inner,insert_inner]
  · simp
end

section
/-! ## Contraction in the extra position of the exterior polynomial -/

open Order Minor

theorem sum_bend (m : ℂ) (P : Fin q → Fin q → Module.End ℂ V)
    (f : Fin q → Indices d q → V) (b : Fin q) (B : Indices d q) :
    (∑ a, ∑ c, P a c ((-m) • (if c = b then f a B else 0) +
      ∑ k, if B k = b then f a (Function.update B k c) else 0)) =
    removeTrace m (fun b B ↦ -∑ a, P a b (f a B)) b B := by
  have apply_if (T : Module.End ℂ V) (u : V) (h : Prop) [Decidable h] :
      T (if h then u else 0) = if h then T u else 0 := by split <;> simp
  simp only [map_add,map_smul,map_sum,apply_if,sum_add_distrib,← smul_sum,sum_ite_eq',mem_univ,
    if_true]
  simp only [removeTrace,Minor.link,Minor.cap,sum_neg_distrib,smul_neg,neg_smul]
  rw [sub_eq_add_neg]
  congr 1
  simp_rw [sum_comm (s := (univ : Finset (Fin q))) (t := (univ : Finset (Fin d)))]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  by_cases h : B k = b
  · simp only [if_pos h,neg_neg]
    rw [sum_comm]
  · simp [h]

namespace Realization

def contracted (_U : Realization A C E t) (L : Space q)
    (S : (L.contragredient.source d).V →ₗ[ℂ] C.V) :=
  (C.auxiliary (L.twiceDual.source d) (t-p)
    ((S.comp (adjoint (L.freeCup d))).comp (rMatrix L.twiceDual.minus d (-p)))).comp
      (adjoint (L.freeCap d))

variable {U : Realization A C E t} {S : (L.contragredient.source d).V →ₗ[ℂ] C.V}
    {x : (L.contragredient.source d).V}

theorem contracted_rep (hl : L.Rational) (hs : U.represents (L.contragredient.source d) S x) :
    U.represents (L.contragredient.source d) (U.contracted L S)
      (A.bentStep L t d (-p) x) := by
  have h₁ := (hl.contragredient.twist (-1)).power d
  have h₂ := hl.contragredient.contragredient.twist (-1)
  have hc := U.toCorrespondence.push h₁ (h₂.power (d+1)) hs _ (freeCup_equiv L d)
  have hr := U.natural (h₂.power (d+1)) (h₂.power (d+1)) _ _ hc _ (rMatrix_equiv _ _ (-p))
  rw [rMatrix_adjoint] at hr
  have hp := U.poly (h₂.power d) hr (t-p)
  have ht := U.toCorrespondence.push (h₂.power (d+1)) h₁ hp _ (freeCap_equiv L d)
  rw [bentStep,advance,extraAction,comp_apply,comp_apply,comp_apply,← sub_eq_add_neg]
  exact ht

theorem contracted_coeff (U : Realization A C E t) (L : Space q)
    (S : (L.contragredient.source d).V →ₗ[ℂ] C.V) (v : L.V) (b : Fin q) (B : Indices d q) :
    U.array L.contragredient.minus (U.contracted L S) (L.insertAt b v) B =
    mixed E (fun a ↦ U.array L.contragredient.minus S (L.insertAt a v)) b B := by
  let f := fun a ↦ U.array L.contragredient.minus S (L.insertAt a v)
  have hw (a) : Fixed E (f a) := fun _ ↦ U.fixed _
  have he : Minor.raise E (Minor.down E f) = fun c B ↦ -∑ a, quad E p a c (f a B) :=
    funext fun c ↦ funext fun B ↦ mixed_expand U.units hw c B
  change _ = removeTrace (p-d+1) (Minor.raise E (Minor.down E f)) b B
  rw [he,← sum_bend]
  rw [array,contracted,comp_apply,freeCap_elementary,map_sum,map_sum]
  apply sum_congr rfl
  intro a _
  rw [elementary_next,head_zero,head,Fin.tail_cons,Coeff.auxiliary_apply,map_sum]
  apply sum_congr rfl
  intro c _
  have hc (w : L.twiceDual.minus.V) :
      (L.twiceDual.source d).insertAt c (L.twiceDual.minus.elementary B w) =
      L.twiceDual.minus.elementary (head c B) w := by
    rw [elementary_next,head_zero,head,Fin.tail_cons]
  rw [U.coeff,comp_apply,comp_apply,hc,rMatrix_elementary,map_add,map_smul,map_sum,
    freeCup_elementary,map_add,map_smul,map_sum,map_add,map_smul,map_sum,
    Complex.ofReal_neg,Complex.ofReal_natCast,
    show -(p:ℂ)+d-1 = -(p-d+1:ℂ) by ring]
  congr 1
  congr 1
  · split <;> simp [f,array]
  · apply sum_congr rfl
    intro k _
    rw [freeCup_elementary]
    split <;> simp [f,array]

end Realization
end

/-! ## Transfer of the mixed sign through the exterior quotient -/

namespace Realization
variable {U : Realization A C E t} {S : (L.contragredient.source d).V →ₗ[ℂ] C.V}
    {x : (L.contragredient.source d).V}

theorem mixed_pairing (hl : L.Rational) (hs : U.represents (L.contragredient.source d) S x)
    (hx : L.contragredient.minus.Signed (d := d) (-1) x) (hd : d < p) :
    (U.pairing L.contragredient.minus S (U.contracted L S)).re ≤ 0 := by
  let M := L.contragredient.minus
  let f := fun v a ↦ U.array M S (L.insertAt a v)
  have he (v : L.V) : (∑ a, Minor.gram E U.K (f v a) (Minor.mixed E (f v) a)).re ≤ 0 :=
    Minor.mixed_nonpositive U.units U.unitAdjoint U.positive hd
      (fun a ↦ U.alternating (hl.contragredient.twist (-1)) hs hx _) (fun _ _ ↦ U.fixed _)
  have ht (I : Indices d p) :
      tracePair M U.K (U.minorMap M I S) (U.minorMap M I (U.contracted L S)) =
      ∑ a, ∑ i, U.K (Minor.act E I (f (stdOrthonormalBasis ℂ L.V i) a))
        (Minor.act E I (Minor.mixed E (f (stdOrthonormalBasis ℂ L.V i)) a)) := by
    change tracePair L.defining U.K (U.minorMap M I S) (U.minorMap M I (U.contracted L S)) = _
    rw [trace_tensor]
    apply sum_congr rfl
    intro a _
    rw [tracePair_apply]
    apply sum_congr rfl
    intro i _
    have hh (v : L.V) :
        U.array M (U.contracted L S) (L.insertAt a v) = Minor.mixed E (f v) a :=
      funext fun B ↦ U.contracted_coeff _ _ _ _ _
    rw [columns,columns,comp_apply,comp_apply,minor_apply,minor_apply,hh]
  rw [pairing,sum_congr rfl (fun I _ ↦ ht I)]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Indices d p))) (t := (univ : Finset (Fin (Module.finrank ℂ L.V))))]
  rw [sum_comm,Complex.re_sum]
  exact sum_nonpos fun _ _ ↦ he _

open Order
variable {B : Order q} {D R : Rows} {v : L.Bundle}

theorem mixed_transfer (ha : A.Presents D) (hb : B.Presents R)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D t)
    (U : Realization A C E t) (hl : L.Rational) (hd : d < p)
    (J : Order.Shift A B t d) (h : J.Linked L.contragredient x v) :
    0 ≤ (-(p:ℝ)+d) * (⟪A.bentStep L t d (-p) x,Shift.form A L.contragredient t d x⟫_ℂ).re := by
  have hm := hl.contragredient.twist (-1)
  obtain ⟨S,hs⟩ := U.realize _ (hm.power _) x h.source.weight
  have hh := h.bend ha hb hp ht hl (-p) (1-q-(t+(-(p:ℝ)))) (by ring)
  have hg := U.gram_formula hm hs (U.contracted_rep hl hs) h.signed hh.signed
  rw [fused_hermitian ha hm hp ht (.inr rfl) hh.source.weight h.source.weight hh.signed h.signed] at hg
  rw [Shift.form_apply,← hg]
  apply mul_nonneg_of_nonpos_of_nonpos _ (U.mixed_pairing hl hs h.signed hd)
  have : (d:ℝ) < p := by exact_mod_cast hd
  linarith

end Realization

section
/-! ## The signs at the given rank, including the case of two strict bounds -/

open ClassicalFPP

theorem rank_signs : RankSigns := by
  intro p q G X D S R r s _ _ _ _ hu hx hr hs
  obtain ⟨h₁,h₂⟩ := hx.bounds hu hr hs
  refine ⟨h₁,h₂,fun hd _ ↦ ?_⟩
  have hp : Opposition.positive D := hx.positive hu
  have ht : Opposition.polynomial D 0 := (hx.signs hu).1
  apply hr.reflected
  intro n A B ha hb J L hl
  have hn := (A.card _ ha).symm.trans hx.1
  subst n
  obtain ⟨U⟩ := hx.at_zero hu ha
  obtain ⟨M,hm,rfl⟩ := L.reflect_surj hl
  have hd' : (r:ℝ) < p := by exact_mod_cast hd
  apply J.dual_sign ha hb hp ht hm (t := -p)
  · unfold origin
    push_cast
    ring
  · linarith
  · intro x v h
    exact U.mixed_transfer ha hb hp ht hm hd J h

theorem by_columns (hr : ReturnToRank) (G : UnitaryPair p q) :
    G.Theorem13 := from_lists exterior_signs rank_signs hr G
end

end Upq.Aq

end
