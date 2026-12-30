import Upq.Aq.FreeVolume

/-! # Comparing the two triangles after changing all selected endpoints -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}

section
variable {I J : Indices d n} {x : (L.power d).V}

namespace Order

namespace Shift
variable {m : ℕ} (S : Shift A B a d)
variable {w : L.Bundle}

theorem up_wedge (v : Weight n) (z : ℝ) (w : L.Bundle) :
    (A.reorder S.σ).up (L.source d) v z (L.wedge S.I w) =
    L.wedge S.I ((B.reorder S.σ).up L v z w) := by
  apply (L.source d).bundle_ext
  intro i
  rw [up_apply,wedge_component,wedge_component,up_apply,map_sub,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  have he : (B.reorder S.σ).earlier i j ↔ (A.reorder S.σ).earlier i j := Iff.rfl
  simp only [he]
  split
  · rename_i h
    have hn : j ≠ i := S.σ.symm.injective.ne_iff.mp (ne_of_lt h).symm
    have hh : j ∈ Set.range S.I ∨ i ∉ Set.range S.I := by
      by_cases hj : j ∈ Set.range S.I
      · exact Or.inl hj
      exact Or.inr (((S.earlier_first hj _).mp h).2)
    rw [wedge_component,theta_off S.marks.ordered.injective hn hh]
    exact congrArg (L.minus.theta S.I) (L.twist_off (-1) hn _)
  · exact (map_zero _).symm

theorem down_wedge (hw : w ∈ L.defining.weight B.γ)
    (hq : L.wedge S.I w ∈ (L.source d).defining.weight A.γ) (z : ℝ) :
    (A.reorder S.σ).down (L.source d) S.u z (L.wedge S.I w) =
    L.wedge S.I ((B.reorder S.σ).down L (increased S.I S.u) z w) +
      (L.wedge S.I w - L.minus.swaps d (L.wedge S.I w)) := by
  rw [← S.old.sum] at hq
  rw [← S.new.sum] at hw
  have hh := (A.reorder S.σ).oriented_sum hq z z
  have he := congrArg (L.wedge S.I) ((B.reorder S.σ).oriented_sum hw z z)
  rw [S.up_wedge,wedge_casimir] at hh
  rw [map_add,map_sub,map_smul] at he
  rw [eq_sub_of_add_eq hh,eq_sub_of_add_eq he]
  abel

theorem r_down (hw : w ∈ L.defining.weight B.γ)
    (hq : L.wedge S.I w ∈ (L.source d).defining.weight A.γ)
    (hk : (B.reorder S.σ).blockHighest (n-d) L.defining w) (t : ℝ) :
    rMatrix L.minus d t ((A.reorder S.σ).down (L.source d) S.u (a+t) (L.wedge S.I w)) =
    ((t:ℂ)+d) • L.wedge S.I ((B.reorder S.σ).down L (increased S.I S.u) (a+t) w) := by
  let y := (B.reorder S.σ).down L (increased S.I S.u) (a+t) w
  have hzero : ∀ p, p ∉ Set.range S.I → L.component p (y - ((t:ℂ)-1) • w) = 0 := by
    intro p hp
    unfold y
    rw [map_sub,block_scalar S.new_successive hk ((S.toAlignment.initial p).mpr hp),map_smul,
      Complex.ofReal_add,Complex.ofReal_intCast,Int.cast_add,Int.cast_one,
      show (a:ℂ)+t-(a+1) = (t:ℂ)-1 by ring,sub_self]
  have h₁ := wedge_full S.marks.ordered.injective hzero
  rw [map_sub,map_smul,map_sub,map_smul,sub_eq_zero] at h₁
  have h₂ := (tail_of_wedge S.marks.ordered.injective w).quadratic
  rw [S.down_wedge hw hq,rMatrix_apply,map_add]
  change ((t:ℂ)+d-1) • (L.wedge S.I y + _) + (L.minus.swaps d (L.wedge S.I y) + _) =
    ((t:ℂ)+d) • L.wedge S.I y
  have h₃ := eq_add_of_sub_eq h₁.symm
  rw [h₃,eq_sub_of_add_eq' (eq_add_of_sub_eq h₂).symm]
  module

theorem r_oriented (hl : L.Rational) (hw : w ∈ L.defining.weight B.γ)
    (hq : L.wedge S.I w ∈ (L.source d).defining.weight A.γ)
    (hk : (B.reorder S.σ).blockHighest (n-d) L.defining w) (t : ℝ) :
    rMatrix L.minus d t ((A.reorder S.σ).oriented (L.source d) S.u S.v (a+t) (L.wedge S.I w)) =
    ((t:ℂ)+d) • L.wedge S.I ((B.reorder S.σ).oriented L (increased S.I S.u) S.v (a+t) w) := by
  rw [oriented,oriented,Module.End.mul_apply,Module.End.mul_apply,S.up_wedge]
  apply S.r_down ((B.reorder S.σ).up_weight _ _ hl hw)
  · rw [← S.up_wedge]
    exact (A.reorder S.σ).up_weight _ _ ((hl.twist (-1)).power _) hq
  · exact highest_up hl S.new_successive (by rw [S.new.sum]; exact hw) hk _

end Shift
end Order
end

/-! ## The cleared polynomial on linked pairs -/

namespace Order.Shift
variable {S : Shift A B a d} {x y : (L.defining.source d).V} {v w : L.Bundle} {c : ℝ}

theorem Linked.tail (hl : L.Rational) (h : S.Linked L.defining x v) :
    S.X.f (L.source (d+1)) (A.others L.minus a d (L.restoreExtra d x)) =
    L.wedge S.I (S.Y.f L.defining v) := by
  apply L.rotate_injective d
  rw [← S.X.natural ((hl.twist (-1)).power _) ((hl.defining.twist (-1)).power _)
    _ (L.rotate_equiv d),rotate_product,L.rotate_restore,h.same,wedge,L.rotate_theta]

theorem Linked.tail_weight (hl : L.Rational) (h : S.Linked L.defining x v) :
    A.others L.minus a d (L.restoreExtra d x) ∈ (L.source d).defining.weight A.γ := by
  have hu := h.source.fused (hl.defining.twist (-1)) a (-1)
  have hv := Generated.restore hl hu
  rw [← L.rotate_restore d x,← rotate_product,L.restore_rotate] at hv
  exact hv.weight

theorem r_equiv (L : Space n) (d : ℕ) (t : ℝ) (p q) (y : (L.power (d+1)).V) :
    (L.power (d+1)).E p q (rMatrix L d t y) =
    rMatrix L d t ((L.power (d+1)).E p q y) := by
  rw [rMatrix_apply,map_add,map_smul,swaps_equiv,rMatrix_apply]

theorem Linked.advance (ha : A.Presents D) (hb : B.Presents R)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
    (hl : L.Rational) (h : S.Linked L.defining x v) (t : ℝ) :
    S.Linked L.defining (A.advance L a d t x) (((t:ℂ)+d) • B.P L (a+t) v) := by
  refine ⟨h.source.advance hl a t,advance_alt ha hp ht hl h.source h.signed _,
    .smul _ (.auxiliary hl _ h.target),?_⟩
  have hu := hl.twist (-1)
  have hr := hu.power (d+1)
  have hc : L.wedge S.I (S.Y.f L.defining v) ∈ (L.source d).defining.weight A.γ := by
    rw [← h.tail hl]
    exact S.X.weight hr _ (h.tail_weight hl)
  have hk := S.Y.generated_highest S.new S.new_successive (S.new_ordered hb) h.target
  have hw := S.Y.weight hl.defining _ h.target.weight
  rw [advance_apply,← rotate_product,S.X.natural hr ((hl.defining.twist (-1)).power _)
    _ (L.rotate_equiv d),tail_exchange ha hp ht hu (h.source.restore hl).weight (restore_alt h.signed),
    S.X.natural hr hr _ (r_equiv L.minus d t),S.X.polynomial (hu.power d) _ (h.tail_weight hl),
    h.tail hl,S.r_oriented hl hw hc hk,map_smul,wedge,L.rotate_theta,map_smul,
    S.Y.polynomial hl v h.target.weight,map_smul]

theorem compare_scaled (ha : A.Presents D) (hb : B.Presents R)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
    (hl : L.Rational) (hv : v ∈ S.comparison L.defining c) (t : ℝ) :
    ((t:ℂ)+d) • B.P L (a+t) v ∈ S.comparison L.defining c := by
  obtain ⟨x,hx,he⟩ := hv
  refine ⟨_,hx.advance ha hb hp ht hl t,?_⟩
  intro y w h
  rw [← advance_hermitian ha hp ht hl h.source h.signed hx.source hx.signed,
    he _ _ (h.advance ha hb hp ht hl t),map_smul,inner_smul_left,inner_smul_right,
    map_add,Complex.conj_ofReal,map_natCast,polynomial_adjoint hb hl h.target.weight hx.target.weight]

end Order.Shift

section
/-! ## Positivity after a greedy shift, and the next polynomial sign -/

namespace Order.Shift
variable {S : Shift A B a d} {x y : (L.defining.source d).V} {v w : L.Bundle} {c : ℝ}

open Opposition
theorem subspace_extension {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (U : Submodule ℂ V) (f : ℝ → V) (hf : Continuous f)
    (a : ℤ) (d : ℕ) (h : ∀ t : ℝ, ((t:ℂ)+d) • f (a+t) ∈ U) (z : ℝ) :
    f z ∈ U := by
  have hs : ({(a:ℝ)-d} : Set ℝ)ᶜ ⊆ f ⁻¹' (U : Set V) := by
    intro t (hne : t ≠ (a:ℝ)-d)
    have he : ((t-(a:ℝ):ℝ):ℂ)+d ≠ 0 := by
      rw [← sub_neg_eq_add]
      apply sub_ne_zero.mpr
      have : t - (a:ℝ) ≠ -(d:ℝ) := by intro hc; apply hne; linarith
      exact_mod_cast this
    have hh := h (t-a)
    rw [add_sub_cancel] at hh
    exact (U.smul_mem_iff_of_isUnit he.isUnit).mp hh
  exact closure_minimal hs (U.closed_of_finiteDimensional.preimage hf)
    (dense_compl_singleton ((a:ℝ)-d) z)

variable (ha : A.Presents D) (hb : B.Presents R) (hp : positive D)
    (ht : polynomial D a)
include ha hb hp ht

theorem compare_P (hl : L.Rational) (hv : v ∈ S.comparison L.defining c) (z : ℝ) :
    B.P L z v ∈ S.comparison L.defining c := by
  have he : Continuous (fun t : ℝ ↦ B.P L t v) :=
    (B.P_continuous L).comp (continuous_id.prodMk continuous_const)
  exact subspace_extension (S.comparison L.defining c) _ he a d
    (compare_scaled ha hb hp ht hl hv) z

theorem comparison_generated (S : Shift A B a d) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : Space n, B.generated M ≤ S.comparison M c := by
  obtain ⟨c,hc,he⟩ := S.normalize ha hb hp ht
  refine ⟨c,hc,?_⟩
  intro M w (hw : B.Generated M w)
  induction hw with
  | zero => exact Submodule.zero_mem _
  | add _ _ h g => exact Submodule.add_mem _ h g
  | smul c _ h => exact Submodule.smul_mem _ c h
  | lowest hu hw => exact he _ hu hw
  | natural hl hm f hf _ h => exact compare_map hl hm f hf h
  | auxiliary hl z _ h => exact compare_P ha hb hp ht hl h z

theorem next_sign (hl : L.Rational) (hc : 0 < c)
    (hv : v ∈ S.comparison L.defining c) :
    0 ≤ (⟪B.H L.defining (B.P L (a+1) v),v⟫_ℂ).re := by
  obtain ⟨x,hx,he⟩ := hv
  have h := advance_nonnegative ha hp ht hl hx.source hx.signed
  rw [he _ _ (hx.advance ha hb hp ht hl 1),map_smul,inner_smul_left,map_add,Complex.conj_ofReal,
    map_natCast,← show ((1+(d:ℝ):ℝ):ℂ) = ((1:ℝ):ℂ)+d by simp,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hc) (by positivity)

theorem signs (S : Shift A B a d) (hl : L.Rational) :
    B.Nonnegative L ∧ B.PolyNonnegative L (a+1) := by
  obtain ⟨_,hc,he⟩ := S.comparison_generated ha hb hp ht
  exact ⟨nonnegative_of_generated hb hl fun _ hw ↦ nonnegative ha hp ht hl hc (he _ hw),
    poly_of_generated hb hl fun _ hw ↦ next_sign ha hb hp ht hl hc (he _ hw)⟩

end Order.Shift

open Opposition

/-- Proposition 15.6 (positivity) and Lemma 24.2. -/
theorem Chain.signs (h : Chain D a R d) (hp : positive D) (ht : polynomial D a) :
    positive R ∧ polynomial R (a+1) := by
  constructor
  · intro n C hc L hl
    obtain ⟨A,B,ha,hb,⟨π,hπ⟩,⟨H⟩⟩ := h.align_target hc
    obtain ⟨S⟩ := H.shift ha hb
    exact hπ.nonnegative hl (S.signs ha hb hp ht hl).1
  · intro n C hc L hl
    obtain ⟨A,B,ha,hb,⟨π,hπ⟩,⟨H⟩⟩ := h.align_target hc
    obtain ⟨S⟩ := H.shift ha hb
    rw [Int.cast_add,Int.cast_one]
    exact hπ.poly hl (S.signs ha hb hp ht hl).2
end

end Upq.Angular

end
