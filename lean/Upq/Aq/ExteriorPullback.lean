import Upq.ExtraSolve
import Upq.Aq.Rotation

/-! # The cleared intertwining identity (96) on the alternating summand
The signed transpositions are included in `J`. The argument of the free
factor is `a+t` for the exterior convention. -/

noncomputable section
open LinearMap Finset Equiv

section
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian.Fusion
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {d : ℕ} {H : Module.End ℂ V}
  {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
  {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

def cleared (t : ℝ) : Module.End ℂ (Fixed (tail J)) :=
  ((t:ℂ)+d) • 1 - h.R

theorem cleared_apply (t : ℝ) (x : Fixed (tail J)) :
    h.cleared t x = ((t:ℂ)+d) • x - h.R x := rfl

variable (hr : ∀ t ∈ Set.Ioo (0:ℝ) 1, Function.Injective (B 0 (-t)))

theorem cleared_left (t : ℝ) (x : Fixed (tail J)) :
    h.cleared t (pencil (-h.E) t x) = (((t:ℂ)-1)*(t+d)) • x := by
  have he : h.E x = h.R x - x := by
    change h.E x = x + h.E x - x
    abel
  rw [cleared_apply,pencil_apply,LinearMap.neg_apply,he,map_sub,map_neg,map_sub,
    h.R_twice,map_smul]
  module

theorem cleared_right (t : ℝ) (x : Fixed (tail J)) :
    pencil (-h.E) t (h.cleared t x) = (((t:ℂ)-1)*(t+d)) • x := by
  have he (u) : h.E u = h.R u - u := by
    change h.E u = u + h.E u - u
    abel
  rw [pencil_apply,LinearMap.neg_apply,he,cleared_apply,map_sub,h.R_twice,map_smul]
  module

variable [FiniteDimensional ℂ V]
include hr

theorem cleared_exchange (x : Fixed (tail J)) (t : ℝ) :
    h.S (h.C t (h.cleared t x)) = h.cleared t (h.C t (h.S x)) := by
  have hc := (h.pencil_extra hr).cont
  have he : (fun w : ℝ ↦ h.S (h.C w (h.cleared w x))) =
      fun w ↦ h.cleared w (h.C w (h.S x)) := by
    have hd := ((Set.finite_singleton (-(d:ℝ))).insert (1:ℝ)).countable.dense_compl ℝ
    refine Continuous.ext_on hd ?_ ?_ ?_
    · exact h.S.continuous_of_finiteDimensional.comp (hc.comp
        (continuous_id.prodMk (((Complex.continuous_ofReal.add continuous_const).smul
          continuous_const).sub continuous_const)))
    · have hb : Continuous fun w ↦ h.C w (h.S x) := hc.comp (continuous_id.prodMk continuous_const)
      exact ((Complex.continuous_ofReal.add continuous_const).smul hb).sub
        (h.R.continuous_of_finiteDimensional.comp hb)
    intro w (hw : w ∉ ({1,-(d:ℝ)} : Set ℝ))
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hw
    have hn : ((w:ℂ)-1)*((w:ℂ)+d) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hw.1))
        (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (by exact_mod_cast hw.2))
    apply smul_right_injective _ hn
    have e := congrArg (h.cleared w) ((h.pencil_extra hr).exchange w (h.cleared w x))
    rw [h.cleared_left,h.cleared_right,map_smul,map_smul,map_smul] at e
    exact e
  exact congrFun he t

theorem cleared_symmetric (t : ℝ) :
    (compress (Fixed (tail J)) H * h.S * h.C t * h.cleared t).IsSymmetric := by
  let G := compress (Fixed (tail J)) H
  have hs : (G * h.S).IsSymmetric := h.later_positive.1
  have hc : (G * h.C t).IsSymmetric := (h.pencil_extra hr).adj t
  have hu : (G * h.cleared t).IsSymmetric := by
    rw [cleared,mul_sub,mul_smul_comm,mul_one]
    exact (IsSymmetric.smul (by simp) (compress_symm _ h.metric.1)).sub h.R_symmetric
  intro x y
  change ⟪G (h.S (h.C t (h.cleared t x))),y⟫_ℂ = ⟪x,G (h.S (h.C t (h.cleared t y)))⟫_ℂ
  have hg : G.IsSymmetric := compress_symm _ h.metric.1
  rw [h.cleared_exchange hr y t]
  exact (hs _ _).trans ((hg _ _).symm.trans
    ((hc _ _).trans ((hg _ _).symm.trans (hu _ _))))

theorem cleared_positive :
    (compress (Fixed (tail J)) H * h.S * h.C 1 * h.cleared 1).IsPositive := by
  refine ⟨h.cleared_symmetric hr 1,fun x ↦ ?_⟩
  have he : h.cleared 1 x = (d+1:ℂ) • h.Z x := by
    rw [cleared_apply,h.Z_apply,smul_sub,smul_inv_smul₀ (rank_ne d),Complex.ofReal_one,add_comm]
  have hp := (h.negative_part hr).2 x
  rw [Module.End.mul_apply,he,map_smul,inner_smul_left,map_add,map_natCast,map_one,
    ← show ((d+1:ℝ):ℂ) = (d+1:ℂ) by simp]
  change 0 ≤ Complex.re _
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) hp

end Upq.Hermitian.Fusion
end

section
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}
namespace Order
variable {i j : Fin (d+1)} {x : (L.power (d+1)).V}
open Hermitian

section
/-! ## The polynomial family on a free factor and an alternating tail -/

def rMatrix (L : Space n) (d : ℕ) (t : ℝ) : Module.End ℂ (L.power (d+1)).V :=
  ((t:ℂ)+d-1) • 1 + L.swaps d

theorem rMatrix_apply (L : Space n) (d : ℕ) (t : ℝ) (x : (L.power (d+1)).V) :
    rMatrix L d t x = ((t:ℂ)+d-1) • x + L.swaps d x := rfl

theorem extra_injective (A : Order n) (hl : L.Rational) (a : ℤ)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Function.Injective (A.family (d := d) hl a (-1) 0 (-t)) := by
  intro u v he
  apply Subtype.ext
  apply A.position_injective L 0 ((a:ℝ) + 1*(t+↑(0:ℕ)))
    (fun _ ↦ lattice_gap _ _ ht (Or.inl rfl) 0) (fun _ ↦ lattice_gap _ _ ht (Or.inl rfl) 0)
  have hh := congrArg Subtype.val he
  rw [family_val,family_val,neg_one_mul,neg_neg] at hh
  rw [Nat.cast_zero,add_zero,one_mul]
  exact hh

abbrev exteriorSpace (L : Space n) (d : ℕ) (γ : Weight n) :=
  Fusion.Fixed (Fusion.tail (L.signedSwap (d := d+1) γ (-1)))

def tailVector (hx : x ∈ (L.power (d+1)).weight γ) (hs : L.TailAlt d x) :
    exteriorSpace L d γ :=
  ⟨⟨x,hx⟩,fun i j hij ↦ Subtype.ext (by
    rw [Fusion.tail,signed_val]
    change ((-1:ℝ):ℂ) • L.shuffle (swap i.succ j.succ) x = x
    simp [hs i j hij])⟩

theorem tailVector_alt (w : exteriorSpace L d γ) : L.TailAlt d w.val.val := by
  intro i j hij
  have h := congrArg Subtype.val (w.property i j hij)
  rw [Fusion.tail,signed_val] at h
  simpa [neg_eq_iff_eq_neg] using h

variable {hl : L.Rational}
    (h : Fusion (A.restricted (hl.power (d+1))) (L.signedSwap A.γ (-1)) (A.family hl a (-1)))
    (w : exteriorSpace L d A.γ)
include h

theorem exterior_S : (h.S w).val.val = A.others L a d w.val.val := by
  change (Fusion.laterProduct (A.family hl a (-1)) w.val).val = _
  rw [Fusion.laterProduct,Fusion.products,others]
  apply map_prod_apply Subtype.val
  intro i y
  rw [family_val,neg_one_mul,← sub_eq_add_neg]

theorem exterior_C (t : ℝ) : (h.C t w).val.val = A.P (L.power d) (a+t) w.val.val := by
  change (A.family hl a (-1) 0 (-t) w.val).val = _
  rw [family_val,neg_one_mul,neg_neg,position_first]

theorem exterior_R : (h.R w).val.val = w.val.val - L.swaps d w.val.val := by
  rw [h.R_val,Fusion.symmetrize_apply,Submodule.coe_add,Submodule.coe_sum,
    swaps_apply,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [signed_val,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]

theorem exterior_cleared (t : ℝ) : (h.cleared t w).val.val = rMatrix L d t w.val.val := by
  rw [h.cleared_apply,Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,exterior_R,rMatrix_apply,sub_smul,one_smul]
  abel
end

section
/-! ## The intertwining and sign of the induced polynomial -/

def extraAction (A : Order n) (L : Space n) (a : ℤ) (d : ℕ) (t : ℝ) :
    Module.End ℂ (L.power (d+1)).V := A.P (L.power d) (a+t) * rMatrix L d t

def extraMetric (A : Order n) (L : Space n) (a : ℤ) (d : ℕ) :
    Module.End ℂ (L.power (d+1)).V := A.H (L.power (d+1)) * A.others L a d

variable {hl : L.Rational}
    (h : Fusion (A.restricted (hl.power (d+1))) (L.signedSwap A.γ (-1)) (A.family hl a (-1)))
    (w w' : exteriorSpace L d A.γ)

include h in
theorem exterior_metric (t : ℝ) :
    ⟪(compress (exteriorSpace L d A.γ) (A.restricted (hl.power (d+1))) * h.S *
      h.C t * h.cleared t) w,w'⟫_ℂ =
    ⟪A.extraMetric L a d (A.extraAction L a d t w.val.val),w'.val.val⟫_ℂ := by
  simp only [Module.End.mul_apply]
  rw [compress_form]
  change ⟪A.H (L.power (d+1)) (h.S (h.C t (h.cleared t w))).val.val,w'.val.val⟫_ℂ = _
  rw [exterior_S,exterior_C,exterior_cleared]
  rfl

variable (ha : A.Presents D) (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
    (hl' : L.Rational) (hx : x ∈ (L.power (d+1)).weight A.γ) (hs : L.TailAlt d x)
include ha hp ht hl' hx hs

theorem tail_exchange (t : ℝ) :
    A.others L a d (A.extraAction L a d t x) =
    rMatrix L d t (A.P (L.power d) (a+t) (A.others L a d x)) := by
  let g := fusion hl' ha hp ht (.inr rfl) d
  have e := congrArg (fun w : exteriorSpace L d A.γ ↦ w.val.val)
    (g.cleared_exchange (A.extra_injective hl' a) (tailVector hx hs) t)
  dsimp only at e
  rw [exterior_S,exterior_C,exterior_cleared,exterior_cleared,exterior_C,exterior_S] at e
  exact e

theorem extra_action_mem (t : ℝ) :
    A.extraAction L a d t x ∈ (L.power (d+1)).weight A.γ ∧
      L.TailAlt d (A.extraAction L a d t x) := by
  let g := fusion hl' ha hp ht (.inr rfl) d
  let w := g.C t (g.cleared t (tailVector hx hs))
  have he : w.val.val = A.extraAction L a d t x := by
    unfold w
    rw [exterior_C,exterior_cleared]
    rfl
  rw [← he]
  exact ⟨w.val.property,tailVector_alt _⟩

theorem extra_adjoint {y : (L.power (d+1)).V}
    (hy : y ∈ (L.power (d+1)).weight A.γ) (hq : L.TailAlt d y) (t : ℝ) :
    ⟪A.extraMetric L a d (A.extraAction L a d t x),y⟫_ℂ =
    ⟪x,A.extraMetric L a d (A.extraAction L a d t y)⟫_ℂ := by
  let g := fusion hl' ha hp ht (.inr rfl) d
  have he := g.cleared_symmetric (A.extra_injective hl' a) t (tailVector hx hs) (tailVector hy hq)
  rw [← inner_conj_symm (tailVector hx hs),exterior_metric,exterior_metric,inner_conj_symm] at he
  exact he

theorem extra_positive :
    0 ≤ (⟪A.extraMetric L a d (A.extraAction L a d 1 x),x⟫_ℂ).re := by
  let g := fusion hl' ha hp ht (.inr rfl) d
  have he := (g.cleared_positive (A.extra_injective hl' a)).2 (tailVector hx hs)
  rw [exterior_metric] at he
  exact he
end

end Order
end Upq.Angular
end

end
