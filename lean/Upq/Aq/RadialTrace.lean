import Upq.Aq.FiniteEuler
import Mathlib.Analysis.Complex.MeanValue

/-! # Constant terms of Laurent monomials and simple fractions on a circle -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf
open Real Metric
namespace Annulus
variable {n p q : ℕ} {r : ℝ} {y : ℂ}

theorem norm_on {z : ℂ} (h : z ∈ sphere (0 : ℂ) r) : ‖z‖ = r := by
  simpa only [mem_sphere,dist_zero_right] using h

theorem unit_bound {z : ℂ} (h : z ∈ closure (ball (0 : ℂ) |(1:ℝ)|)) : ‖z‖ ≤ 1 := by
  simpa [Metric.mem_closedBall] using closure_ball_subset_closedBall h

theorem mono (r : ℝ) (t : ℤ) :
    circleAverage (fun z ↦ z ^ t) 0 r = if t = 0 then 1 else 0 := by
  rcases t with k|k
  · simp only [Int.ofNat_eq_natCast,zpow_natCast]
    have h : Differentiable ℂ (fun z : ℂ ↦ z^k) := by fun_prop
    rw [h.diffContOnCl.circleAverage]
    cases k <;> simp
    omega
  rw [circleAverage_eq_circleAverage_zero_one,← circleAverage_zero_one_congr_inv]
  have h (z : ℂ) : ((r:ℂ)*z⁻¹+0)^Int.negSucc k = ((r:ℂ)⁻¹*z)^(k+1) := by
    rw [add_zero,zpow_negSucc,← inv_pow,mul_inv,inv_inv]
  simp only [h]
  have hd : Differentiable ℂ (fun z : ℂ ↦ ((r:ℂ)⁻¹*z)^(k+1)) := by fun_prop
  rw [hd.diffContOnCl.circleAverage]
  simp

theorem outside (hr : 0 < r) (h : r < ‖y‖) :
    circleAverage (fun z ↦ (1 - z/y)⁻¹) 0 r = 1 := by
  have hy : y ≠ 0 := norm_pos_iff.mp (hr.trans h)
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z/y)⁻¹) (closure (ball 0 |r|)) := by
    apply DifferentiableOn.inv (by fun_prop)
    intro z hz
    have hl : ‖z‖ ≤ r := by
      simpa [Metric.mem_closedBall,abs_of_pos hr] using closure_ball_subset_closedBall hz
    intro he
    have heq := (div_eq_one_iff_eq hy).mp (sub_eq_zero.mp he).symm
    exact (not_lt.mpr hl) (heq.symm ▸ h)
  rw [hd.diffContOnCl.circleAverage]
  simp

theorem inside (hr : 0 < r) (hy : y ≠ 0) (h : ‖y‖ < r) :
    circleAverage (fun z ↦ (1 - z/y)⁻¹) 0 r = 0 := by
  rw [circleAverage_eq_circleAverage_zero_one,← circleAverage_zero_one_congr_inv]
  have hl (z : ℂ) (hz : ‖z‖ ≤ 1) : y*z ≠ (r:ℂ) := by
    intro he
    have ht : ‖y*z‖ ≤ ‖y‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hz
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at ht
    exact (not_lt.mpr ht) h
  let f := fun z : ℂ ↦ y*z/(y*z-(r:ℂ))
  have hd : DifferentiableOn ℂ f (closure (ball 0 |(1:ℝ)|)) := by
    apply DifferentiableOn.div (by fun_prop) (by fun_prop)
    exact fun z hz ↦ sub_ne_zero.mpr (hl z (unit_bound hz))
  refine (circleAverage_congr_sphere (f₂ := f) ?_).trans (hd.diffContOnCl.circleAverage.trans ?_)
  · intro z hz
    have he : ‖z‖ = 1 := by simpa using norm_on hz
    have hz' : z ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
    dsimp [f]
    rw [add_zero]
    field_simp
  simp [f]

section
open Laurent

/-! ## Analytic and algebraic Laurent coefficients of a simple pole -/

theorem on_nonzero (hr : 0 < r) {z : ℂ} (hz : z ∈ sphere (0:ℂ) r) : z ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_on hz).trans_ne hr.ne')

theorem on_ne (h : ‖y‖ ≠ r) {z : ℂ} (hz : z ∈ sphere (0:ℂ) r) : z ≠ y :=
  fun he ↦ h (he ▸ norm_on hz)

def term (y : ℂ) (d : ℤ) (z : ℂ) := z ^ (-d) * (1 - z / y)⁻¹

theorem integrable (hr : 0 < r) (hy : y ≠ 0) (h : ‖y‖ ≠ r) (d : ℤ) :
    CircleIntegrable (term y d) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  apply ContinuousOn.mul (continuousOn_id.zpow₀ _ (fun z hz ↦ .inl (on_nonzero hr hz)))
  exact (continuousOn_const.sub (continuousOn_id.div_const y)).inv₀
    (fun z hz he ↦ on_ne h hz ((div_eq_one_iff_eq hy).mp (sub_eq_zero.mp he).symm))

theorem recurrence (hr : 0 < r) (hy : y ≠ 0) (h : ‖y‖ ≠ r) (d : ℤ) :
    circleAverage (term y (d+1)) 0 r * y - circleAverage (term y d) 0 r =
      (if d+1 = 0 then 1 else 0) * y := by
  have he : circleAverage (fun z ↦ y • term y (d+1) z - term y d z) 0 r =
      circleAverage (fun z ↦ y • z ^ (-(d+1))) 0 r := by
    apply circleAverage_congr_sphere
    intro z hz
    rw [abs_of_pos hr] at hz
    have hn := on_nonzero hr hz
    have hg := sub_ne_zero.mpr (on_ne h hz).symm
    have hz' : z ^ (-d) = z ^ (-(d+1)) * z := by rw [← zpow_add_one₀ hn]; congr 1; omega
    simp only [term,smul_eq_mul,hz']
    field_simp
  rw [circleAverage_fun_sub (f₁ := fun z ↦ y • term y (d+1) z) (f₂ := term y d)
    (integrable hr hy h _).const_smul (integrable hr hy h _),
    circleAverage_fun_smul,circleAverage_fun_smul,mono] at he
  simpa only [neg_eq_zero,smul_eq_mul,mul_comm y] using he

theorem pole (hr : 0 < r) (Y : Torus q) (B : Fin q → Prop)
    (h : ∀ j, if B j then ‖Y.y j‖ < r else r < ‖Y.y j‖)
    (d : ℤ) (j : Fin q) :
    circleAverage (term (Y.y j) d) 0 r = coefficient Y B d (geo (Y.y j)) := by
  have hn : ‖Y.y j‖ ≠ r := by
    have := h j
    split at this
    · exact this.ne
    exact this.ne'
  induction d using Int.induction_on with
  | zero =>
    rw [expansion,series]
    unfold term
    simp only [neg_zero,zpow_zero,one_mul,le_refl,if_true]
    have he := h j
    by_cases hb : B j
    · rw [if_pos hb] at he
      rw [if_pos hb,sub_self,inside hr (Y.nz j) he]
    rw [if_neg hb] at he
    rw [if_neg hb,sub_zero,outside hr he]
  | succ i hi =>
    apply mul_right_cancel₀ (Y.nz j)
    have h₁ := recurrence hr (Y.nz j) hn ↑i
    rw [hi] at h₁
    exact sub_left_inj.mp (h₁.trans (Laurent.recurrence Y B ↑i j).symm)
  | pred i hi =>
    have h₁ := recurrence hr (Y.nz j) hn (-↑i - 1)
    have h₂ := Laurent.recurrence Y B (-↑i - 1) j
    rw [sub_add_cancel] at h₁ h₂
    rw [hi] at h₁
    exact sub_right_inj.mp (h₁.trans h₂.symm)

section
/-! ## Integration of the product of simple fractions in any annulus -/

variable (Y : Torus q) (B : Fin q → Prop)
  (h : ∀ j, if B j then ‖Y.y j‖ < r else r < ‖Y.y j‖)

include h in
theorem separate (j : Fin q) : ‖Y.y j‖ ≠ r := by
  have := h j
  split at this
  · exact this.ne
  exact this.ne'

include h in
theorem expansion (hr : 0 < r) (d : ℤ) (s : Finset (Fin q)) :
    circleAverage (fun z ↦ z ^ (-d) * ∏ j ∈ s, (1 - z / Y.y j)⁻¹) 0 r =
      coefficient Y B d (∏ j ∈ s, geo (Y.y j)) := by
  by_cases hs : s = ∅
  · simp only [hs,prod_empty,mul_one,mono,neg_eq_zero,coeff_one]
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let a (i : Fin s.card) := (e i).val
  let V : Torus s.card := ⟨Y.y ∘ a,fun i ↦ Y.nz (a i),
    Y.distinct.comp (Subtype.val_injective.comp e.injective)⟩
  have he {R : Type} [CommMonoid R] (f : ℂ → R) :
      (∏ j ∈ s, f (Y.y j)) = ∏ i, f (V.y i) :=
    (prod_coe_sort s _).symm.trans (e.prod_comp (fun j ↦ f (Y.y j.val))).symm
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  let F (i : Fin s.card) := fun z ↦ (divisor V.y i)⁻¹ • term (V.y i) d z
  have hc (i : Fin s.card) (_ : i ∈ univ) : CircleIntegrable (F i) 0 r :=
    (integrable hr (V.nz i) (separate Y B h (a i)) d).const_smul
  have hh : circleAverage (fun z ↦ z ^ (-d) * ∏ j ∈ s, (1 - z / Y.y j)⁻¹) 0 r =
      ∑ i, circleAverage (F i) 0 r := by
    rw [← circleAverage_fun_sum hc]
    apply circleAverage_congr_sphere
    intro z hz
    rw [abs_of_pos hr] at hz
    dsimp only
    rw [he (fun y ↦ (1 - z/y)⁻¹),partial_fractions hp V.nz V.distinct z
      (fun i ↦ on_ne (separate Y B h (a i)) hz),mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [F,term,smul_eq_mul]
    ring
  rw [hh,he geo,V.fractions hp,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  unfold F
  rw [circleAverage_fun_smul]
  exact congrArg ((divisor V.y i)⁻¹ • ·) (pole hr Y B h d (a i))
end
end

section
/-! ## The determinant and symmetric algebra of the noncompact radical -/

variable {K : Type} [Field K] {z u : K} (a : ℤ) (B : Fin q → ℤ)

/-- For a root of weight w, det ⊗ Sym contributes w/(1-w).
Coordinates in the same Levi factor contribute one. -/
def kernel (a b : ℤ) (z u : K) : K :=
  if a < b then z/u * (1 - z/u)⁻¹
  else if b < a then u/z * (1 - u/z)⁻¹ else 1

def factor (a b : ℤ) (u : K) := if a < b then u⁻¹ else if b < a then -1 else 1

def degree (a b : ℤ) : ℤ := if a < b then 1 else 0

theorem factor_eq (b : ℤ) (hz : z ≠ 0) (hu : u ≠ 0) (h : z ≠ u) :
    kernel a b z u = factor a b u * (z ^ degree a b *
      (if a ≠ b then (1-z/u)⁻¹ else 1)) := by
  rcases lt_trichotomy a b with hl|rfl|hl
  · simp only [kernel,factor,degree,hl,if_pos hl.ne,if_true,zpow_one,div_eq_mul_inv]
    ring
  · simp [kernel,factor,degree]
  simp only [kernel,factor,degree,not_lt.mpr hl.le,hl,if_pos hl.ne',if_true,if_false,zpow_zero]
  have h₁ := sub_ne_zero.mpr h
  have h₂ := sub_ne_zero.mpr h.symm
  field_simp
  ring

def scale (v : Fin q → K) := ∏ j, factor a (B j) (v j)
def level := ∑ j, degree a (B j)
def outer := univ.filter (fun j ↦ a ≠ B j)

theorem row (v : Fin q → K) (hz : z ≠ 0) (hv : ∀ j, v j ≠ 0) (h : ∀ j, z ≠ v j)
    (m : ℤ) :
    z^m * ∏ j, kernel a (B j) z (v j) =
    scale a B v * (z^(m + level a B) * ∏ j ∈ outer a B, (1-z/v j)⁻¹) := by
  have he (j) := factor_eq a (B j) hz (hv j) (h j)
  simp only [he,prod_mul_distrib,scale,level,outer,prod_filter,zpow_add₀ hz,power_sum hz]
  ring

theorem scale_map (Y : Torus q) :
    scale a B (RatFunc.C ∘ Y.y) = (RatFunc.C (scale a B Y.y) : Rat) := by
  rw [scale,scale,map_prod]
  apply prod_congr rfl
  intro j _
  unfold factor
  split_ifs <;> simp
end

section
/-! ## The ordinary torus integral evaluates the upper constant term -/

open Laurent

variable (Y : Torus q) (a : ℤ) (B : Fin q → ℤ)

theorem average (hr : 0 < r) (h : ∀ j, if B j < a then ‖Y.y j‖ < r else r < ‖Y.y j‖)
    (m : ℤ) :
    circleAverage (fun z ↦ z^m * ∏ j, kernel a (B j) z (Y.y j)) 0 r =
      coefficient Y (fun j ↦ B j < a) 0
        (RatFunc.X ^ m * ∏ j, kernel a (B j) RatFunc.X (RatFunc.C (Y.y j))) := by
  let T := fun j ↦ B j < a
  have hT : ∀ j, @ite Prop (T j) (Classical.propDecidable _) (‖Y.y j‖ < r) (r < ‖Y.y j‖) := by
    intro j
    have hh := h j
    by_cases hj : B j < a <;> simp [T,hj] at hh ⊢ <;> exact hh
  let d := -(m + level a B)
  let f (z : ℂ) := z ^ (-d) * ∏ j ∈ outer a B, (1-z/Y.y j)⁻¹
  have he : circleAverage (fun z ↦ z^m * ∏ j, kernel a (B j) z (Y.y j)) 0 r =
      circleAverage (fun z ↦ scale a B Y.y • f z) 0 r := by
    apply circleAverage_congr_sphere
    intro z hz
    rw [abs_of_pos hr] at hz
    simpa only [f,d,neg_neg,smul_eq_mul] using row a B Y.y (on_nonzero hr hz) Y.nz
      (fun j ↦ on_ne (separate Y T hT j) hz) m
  rw [he,circleAverage_fun_smul,show circleAverage f 0 r = _ from expansion Y T hT hr d (outer a B)]
  have he' := row a B (RatFunc.C ∘ Y.y) RatFunc.X_ne_zero
    (fun j ↦ rat_nz (Y.nz j)) (fun j ↦ rat_ne (Y.y j)) m
  rw [scale_map] at he'
  simp only [Function.comp_apply] at he'
  rw [he',← RatFunc.algebraMap_eq_C,← Algebra.smul_def,map_smul,coeff_shift,zero_sub]
  rfl

/-- The lower radii are 1 through q. The circle of the upper variable
separates the earlier lower blocks from the remaining lower blocks. -/
def radius := ((univ.filter fun j ↦ B j < a).card:ℝ) + 1/2

theorem positive : 0 < radius a B := by unfold radius; positivity

theorem radii (hB : Monotone B) (g : Contours.Domain q) (j : Fin q) :
    if B j < a then ‖(Contours.point g).y j‖ < radius a B
    else radius a B < ‖(Contours.point g).y j‖ := by
  simp only [Contours.point,norm_mul,Complex.norm_natCast,Circle.norm_coe,mul_one,radius]
  split
  next h =>
    have he : Iic j ⊆ univ.filter (fun i ↦ B i < a) := fun i hi ↦
      mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (hB (mem_Iic.mp hi)) h⟩
    have ht := card_le_card he
    rw [Fin.card_Iic] at ht
    exact lt_add_of_le_of_pos (Nat.cast_le.mpr ht) (by norm_num)
  next h =>
    have he : univ.filter (fun i ↦ B i < a) ⊆ Iio j := fun i hi ↦
      mem_Iio.mpr (lt_of_not_ge (fun h' ↦ h ((hB h').trans_lt (mem_filter.mp hi).2)))
    have ht := card_le_card he
    rw [Fin.card_Iio] at ht
    push_cast
    linarith [(Nat.cast_le (α := ℝ)).mpr ht]
end

end Annulus
end Upq.Aq.Pf

end
