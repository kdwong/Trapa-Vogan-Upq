import Upq.Aq.FinalBlock

/-! # The Laurent monomials and the simple poles -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n : ℕ} {L E : Multiset ℤ}
namespace Laurent
local notation "𝕏" => (RatFunc.X : Rat)
local notation "ι" => algebraMap (Polynomial ℂ) Rat

theorem powers_independent : LinearIndependent ℂ (fun i : ℤ ↦ 𝕏 ^ i) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let m := s.min' ⟨i,hi⟩
  have hm (j : ℤ) (hj : j ∈ s) : m ≤ j := s.min'_le _ hj
  have hp : ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ (j-m).toNat = 0 := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_sum,map_zero,← zero_div (𝕏 ^ m),← hg,Finset.sum_div]
    apply sum_congr rfl
    intro j hj
    rw [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm _ hj)),zpow_sub₀ RatFunc.X_ne_zero,
      Algebra.smul_def,RatFunc.algebraMap_eq_C,mul_div_assoc]
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (i-m).toNat) hp
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero] at hc
  rw [sum_eq_single_of_mem i hi] at hc
  · simpa using hc
  intro j hj hji
  exact if_neg (by have := hm i hi; have := hm j hj; omega)

/-- Rational functions admitting a denominator nonzero at y. -/
def regular (y : ℂ) : Submodule ℂ Rat where
  carrier := {f | ∃ a b : Polynomial ℂ, b.eval y ≠ 0 ∧ f * ι b = ι a}
  zero_mem' := ⟨0,1,by simp,by simp⟩
  add_mem' := by
    rintro f g ⟨a,b,hb,hf⟩ ⟨c,d,hd,hg⟩
    refine ⟨a*d+c*b,b*d,by rw [Polynomial.eval_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,← hf,← hg]
    ring
  smul_mem' := by
    rintro z f ⟨a,b,hb,hf⟩
    refine ⟨Polynomial.C z * a,b,hb,?_⟩
    rw [map_mul,RatFunc.algebraMap_C,Algebra.smul_def,RatFunc.algebraMap_eq_C,mul_assoc,hf]

theorem regular_power {y : ℂ} (hy : y ≠ 0) (i : ℤ) : 𝕏 ^ i ∈ regular y := by
  cases i with
  | ofNat m =>
    exact ⟨Polynomial.X ^ m,1,by simp,by simp [Int.ofNat_eq_natCast,RatFunc.algebraMap_X]⟩
  | negSucc m =>
    refine ⟨1,Polynomial.X ^ (m+1),by simp [hy],?_⟩
    rw [map_pow,RatFunc.algebraMap_X,zpow_negSucc,inv_mul_cancel₀
      (pow_ne_zero _ RatFunc.X_ne_zero),map_one]

theorem geo_identity {z : ℂ} (hz : z ≠ 0) :
    geo z * (RatFunc.C z - 𝕏) = RatFunc.C z := by
  have h := rat_nz hz
  have ht := sub_ne_zero.mpr (rat_ne z).symm
  unfold geo
  field_simp

theorem regular_geo {y z : ℂ} (hz : z ≠ 0) (h : z ≠ y) : geo z ∈ regular y := by
  refine ⟨Polynomial.C z,Polynomial.C z - Polynomial.X,by simp [sub_ne_zero.mpr h],?_⟩
  rw [map_sub,RatFunc.algebraMap_C,RatFunc.algebraMap_X,geo_identity hz]

theorem pole {y : ℂ} (hy : y ≠ 0) : geo y ∉ regular y := by
  rintro ⟨a,b,hb,hf⟩
  have h : Polynomial.C y * b = a * (Polynomial.C y - Polynomial.X) := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul,map_mul,map_sub,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
      ← hf,mul_right_comm (geo y),geo_identity hy]
  have : y * b.eval y = 0 := by simpa using congrArg (Polynomial.eval y) h
  exact mul_ne_zero hy hb this

theorem poles (Y : Torus q) (g : Fin q → ℂ)
    (h : ∑ j, g j • geo (Y.y j) ∈ Submodule.span ℂ (Set.range (fun i : ℤ ↦ 𝕏 ^ i))) :
    ∀ i, g i = 0 := by
  intro i
  have hl : Submodule.span ℂ (Set.range (fun j : ℤ ↦ 𝕏 ^ j)) ≤ regular (Y.y i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact regular_power (Y.nz i) j
  have hsum : ∑ j ∈ univ.erase i, g j • geo (Y.y j) ∈ regular (Y.y i) := by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (regular_geo (Y.nz j) (Y.distinct.ne (ne_of_mem_erase hj)))
  have ht := hl h
  rw [← sum_erase_add _ _ (mem_univ i)] at ht
  by_contra hi
  exact pole (Y.nz i) (((regular _).smul_mem_iff hi).mp
    (((regular _).add_mem_iff_right hsum).mp ht))

def terms (Y : Torus q) : ℤ ⊕ Fin q → Rat :=
  Sum.elim (fun i ↦ 𝕏 ^ i) (fun i ↦ geo (Y.y i))

theorem independent (Y : Torus q) : LinearIndependent ℂ (terms Y) := by
  refine linearIndependent_sum.mpr ⟨powers_independent,Fintype.linearIndependent_iff.mpr ?_,
    Submodule.disjoint_def.mpr ?_⟩
  · intro g hg
    apply poles Y g
    change ∑ i, g i • geo (Y.y i) = 0 at hg
    rw [hg]
    exact Submodule.zero_mem _
  intro x hx hy
  obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
  have hp := poles Y g hx
  simp [hp]

theorem interpolate {α : Type} {V : Type} [AddCommGroup V] [Module ℂ V] {v : α → V}
    (h : LinearIndependent ℂ v) (c : α → ℂ) : ∃ l : V →ₗ[ℂ] ℂ, ∀ i, l (v i) = c i := by
  let b := Module.Basis.span h
  obtain ⟨l,hl⟩ := (b.constr ℂ c).exists_extend
  refine ⟨l,fun i ↦ ?_⟩
  have hi := LinearMap.congr_fun hl (b i)
  rw [Module.Basis.constr_basis] at hi
  simpa only [b,LinearMap.comp_apply,Module.Basis.span_apply,Submodule.subtype_apply] using hi

def values (B : Fin q → Prop) : ℤ ⊕ Fin q → ℂ :=
  Sum.elim (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if B i then 0 else 1)

/-- Constant term in the prescribed expansions of the simple poles. -/
def constant (Y : Torus q) (B : Fin q → Prop) : Rat →ₗ[ℂ] ℂ :=
  (interpolate (independent Y) (values B)).choose

theorem constant_power (Y : Torus q) (B : Fin q → Prop) (i : ℤ) :
    constant Y B (𝕏 ^ i) = if i = 0 then 1 else 0 :=
  (interpolate (independent Y) (values B)).choose_spec (Sum.inl i)

theorem constant_geo (Y : Torus q) (B : Fin q → Prop) (i : Fin q) :
    constant Y B (geo (Y.y i)) = if B i then 0 else 1 :=
  (interpolate (independent Y) (values B)).choose_spec (Sum.inr i)

def coefficient (Y : Torus q) (B : Fin q → Prop) (d : ℤ) : Rat →ₗ[ℂ] ℂ :=
  (constant Y B).comp (LinearMap.mulLeft ℂ (𝕏 ^ (-d)))

theorem coeff_one (Y : Torus q) (B : Fin q → Prop) (d : ℤ) :
    coefficient Y B d 1 = if d = 0 then 1 else 0 := by
  change constant Y B (𝕏 ^ (-d) * 1) = _
  simp only [mul_one,constant_power,neg_eq_zero]

theorem coeff_shift (Y : Torus q) (B : Fin q → Prop) (d k : ℤ) (u : Rat) :
    coefficient Y B d (𝕏 ^ k * u) = coefficient Y B (d-k) u := by
  change constant Y B (𝕏 ^ (-d) * (𝕏 ^ k * u)) = constant Y B (𝕏 ^ (-(d-k)) * u)
  rw [← mul_assoc,← zpow_add₀ RatFunc.X_ne_zero,show -d+k = -(d-k) by omega]

theorem coeff_mul (Y : Torus q) (B : Fin q → Prop) (d : ℤ) (y : ℂ) (u : Rat) :
    coefficient Y B d (u * RatFunc.C y) = coefficient Y B d u * y := by
  rw [mul_comm u,mul_comm _ y,← RatFunc.algebraMap_eq_C,← Algebra.smul_def,
    map_smul,smul_eq_mul]

theorem recurrence (Y : Torus q) (B : Fin q → Prop) (d : ℤ) (j : Fin q) :
    coefficient Y B (d+1) (geo (Y.y j)) * Y.y j - coefficient Y B d (geo (Y.y j)) =
    (if d+1 = 0 then 1 else 0) * Y.y j := by
  have h := congrArg (coefficient Y B (d+1)) (geo_identity (Y.nz j))
  rw [mul_sub,map_sub,coeff_mul,mul_comm (geo _),← zpow_one 𝕏,coeff_shift,add_sub_cancel_right,
    ← one_mul (RatFunc.C (Y.y j)),coeff_mul,coeff_one] at h
  exact h

def series (Y : Torus q) (B : Fin q → Prop) (d : ℤ) (j : Fin q) : ℂ :=
  (if 0 ≤ d then Y.y j ^ (-d) else 0) - (if B j then Y.y j ^ (-d) else 0)

theorem series_rec (Y : Torus q) (B : Fin q → Prop) (d : ℤ) (j : Fin q) :
    series Y B (d+1) j * Y.y j - series Y B d j = (if d+1 = 0 then 1 else 0) * Y.y j := by
  have he : Y.y j ^ (-(d+1)) * Y.y j = Y.y j ^ (-d) := by
    rw [← zpow_add_one₀ (Y.nz j),show -(d+1)+1 = -d by omega]
  by_cases hd : d+1 = 0
  · rw [show d = -1 by omega]
    by_cases h : B j <;> simp [series,h]
  unfold series
  split_ifs <;> first | omega | simp only [sub_mul,he]; ring

theorem expansion (Y : Torus q) (B : Fin q → Prop) (d : ℤ) (j : Fin q) :
    coefficient Y B d (geo (Y.y j)) = series Y B d j := by
  induction d using Int.induction_on with
  | zero =>
    change constant Y B (𝕏 ^ (-(0:ℤ)) * _) = _
    simp [series,constant_geo]
    split <;> simp
  | succ i hi =>
    apply mul_right_cancel₀ (Y.nz j)
    have hr := recurrence Y B ↑i j
    rw [hi] at hr
    exact sub_left_inj.mp (hr.trans (series_rec Y B ↑i j).symm)
  | pred i hi =>
    have hs := series_rec Y B (-↑i - 1) j
    have hr := recurrence Y B (-↑i - 1) j
    rw [sub_add_cancel] at hs hr
    rw [hi] at hr
    exact sub_right_inj.mp (hr.trans hs.symm)

/-- Algebraic Laurent coefficients, simultaneously for all choices of expansions. -/
def coefficients (q : ℕ) : Laurent q :=
  ⟨coefficient,coeff_one,coeff_shift,expansion⟩

end Laurent
end Upq.Aq.Pf

end
