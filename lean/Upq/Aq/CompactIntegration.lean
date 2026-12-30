import Upq.Aq.WeightMultiplicity
import Upq.PermuteTypes
import Upq.Aq.LowerExtraction
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! # The finite character on the lower compact torus -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n : ℕ} {L E : Multiset ℤ}

namespace CompactWeights

theorem rearrange_le {V : Space n} (hv : V.Rational) {a b : Fin n → ℤ}
    (h : enum a = enum b) :
    Module.finrank ℂ (V.weight a) ≤ Module.finrank ℂ (V.weight b) := by
  obtain ⟨π,rfl⟩ := enum_equiv h.symm
  obtain ⟨f,hi,hf⟩ := Space.External.permutation hv π
  have hin : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have he := hi x x
    rw [hx,inner_zero_left] at he
    exact inner_self_eq_zero.mp he.symm
  let T := (f.comp (V.weight (b ∘ π)).subtype).codRestrict (V.weight b) (by
    intro v j
    obtain ⟨i,rfl⟩ := π.surjective j
    change V.E (π i) (π i) (f v.val) = _ • f v.val
    rw [hf,v.property i,map_smul]
    rfl)
  have hT : Function.Injective T := fun _ _ he ↦ Subtype.ext (hin (Subtype.ext_iff.mp he))
  exact LinearMap.finrank_le_finrank_of_injective hT

theorem multiplicity (L : Multiset ℤ) (a : Fin n → ℤ) :
    (Module.finrank ℂ ((typeOf n L).weight a) : ℂ) = K n L (enum a) := by
  have h := domRow.rearrange ((enum_card a).trans (Fintype.card_fin n))
  have hv := (simple n L).rational
  exact congrArg Nat.cast (le_antisymm (rearrange_le hv h.symm) (rearrange_le hv h))

def box (n : ℕ) (L : Multiset ℤ) :=
  Fintype.piFinset (fun _ : Fin n ↦ Icc (-(energy L)) (energy L))

theorem in_box (hl : L.card = n) (a : Fin n → ℤ) (ha : K n L (enum a) ≠ 0) :
    a ∈ box n L := by
  have h : energy (enum a) ≤ energy L := by
    rcases (support hl ((enum_card a).trans (Fintype.card_fin n)) ha).2.2 with h|h
    · exact le_of_eq (congrArg energy h)
    exact h.le
  rw [energy,enum_map,enum_total] at h
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : a i ^ 2 ≤ energy L :=
    (single_le_sum (f := fun j ↦ a j ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ i)).trans h
  rw [mem_Icc]
  constructor <;> nlinarith [show 0 ≤ a i * (a i - 1) by
      rcases le_or_gt (a i) 0 with he|he
      · exact mul_nonneg_of_nonpos_of_nonpos he (by omega)
      exact mul_nonneg (by omega) (by omega),
    show 0 ≤ a i * (a i + 1) by
      rcases le_or_gt 0 (a i) with he|he
      · exact mul_nonneg he (by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)]

end CompactWeights

section
open MeasureTheory TopologicalSpace
namespace Contours

section
/-! ## Constant terms on a product of circles with increasing radii -/

abbrev Domain (q : ℕ) := Fin q → Circle

local instance measurableDomain (q : ℕ) : MeasurableSpace (Domain q) := borel _
local instance borelDomain (q : ℕ) : BorelSpace (Domain q) := ⟨rfl⟩

abbrev μ (q : ℕ) : Measure (Domain q) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (Domain q))

theorem mass (q : ℕ) : μ q Set.univ = 1 :=
  Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (Domain q)))

def point (g : Domain q) : Torus q where
  y i := (↑(i.val+1) : ℂ) * (g i : ℂ)
  nz i := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i.val) (Circle.coe_ne_zero _)
  distinct := by
    intro i j he
    have hh := congrArg norm he
    simp only [norm_mul,Complex.norm_natCast,Circle.norm_coe,mul_one] at hh
    exact Fin.ext (Nat.succ.inj (by exact_mod_cast hh))

theorem coordinate (i : Fin q) : Continuous (fun g : Domain q ↦ (point g).y i) :=
  continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))

theorem monomial (a : Fin q → ℤ) : Continuous (fun g : Domain q ↦ torusPower (point g) a) :=
  continuous_finsetProd univ fun i _ ↦ (coordinate i).zpow₀ _ fun g ↦ .inl ((point g).nz i)

def continuousOnProduct (q : ℕ) : Submodule ℂ (Torus q → ℂ) where
  carrier := {f | Continuous (f ∘ point)}
  zero_mem' := continuous_const
  add_mem' := fun {f g} h h' ↦ Continuous.add (f := f ∘ point) (g := g ∘ point) h h'
  smul_mem' := by
    intro z f h
    change Continuous (f ∘ point) at h
    exact continuous_const.smul h

def average (q : ℕ) : continuousOnProduct q →ₗ[ℂ] ℂ where
  toFun f := ∫ g : Domain q, f.val (point g) ∂μ q
  map_add' := by
    intro f g
    exact integral_add
      (Continuous.integrable_of_hasCompactSupport f.property (HasCompactSupport.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport g.property (HasCompactSupport.of_compactSpace _))
  map_smul' := fun z f ↦ integral_smul z (f.val ∘ point)

def ct (q : ℕ) : (Torus q → ℂ) →ₗ[ℂ] ℂ := (average q).exists_extend.choose

theorem ct_apply {f : Torus q → ℂ} (hf : Continuous (fun g ↦ f (point g))) :
    ct q f = ∫ g : Domain q, f (point g) ∂μ q :=
  LinearMap.congr_fun (average q).exists_extend.choose_spec ⟨f,hf⟩

theorem ct_zero : ct q (fun Y ↦ torusPower Y 0) = 1 := by
  rw [ct_apply (monomial _)]
  simp [torusPower,Measure.real,mass]
end

section
attribute [local instance] measurableDomain borelDomain

theorem transform (a : Fin q → ℤ) (g u : Domain q) :
    torusPower (point (g*u)) a =
      (∏ j, (g j : ℂ) ^ a j) * torusPower (point u) a := by
  rw [torusPower,torusPower,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← mul_zpow]
  congr 1
  simp [point,Circle.coe_mul,mul_left_comm]

theorem rotation {a : Fin q → ℤ} (ha : a ≠ 0) :
    ∃ g : Domain q, (∏ j, (g j : ℂ) ^ a j) = -1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  let z := Circle.exp (Real.pi / a i)
  refine ⟨fun j ↦ if j = i then z else 1,?_⟩
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · have hn : (a i:ℝ) ≠ 0 := by exact_mod_cast hi
    simp only [ite_true,← Circle.coe_zpow]
    dsimp only [z]
    rw [← Circle.exp_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ hn,
      Circle.coe_exp,Complex.exp_pi_mul_I]
  intro j _ hj
  simp only [if_neg hj,Circle.coe_one,one_zpow]

theorem ct_nonzero {a : Fin q → ℤ} (ha : a ≠ 0) :
    ct q (fun Y ↦ torusPower Y a) = 0 := by
  rw [ct_apply (monomial a)]
  obtain ⟨g,hg⟩ := rotation ha
  have h := integral_mul_left_eq_self (μ := μ q) (fun u ↦ torusPower (point u) a) g
  simp only [transform,hg,integral_const_mul] at h
  linear_combination -h / 2

theorem quotient (a b : Fin q → ℤ) :
    ct q (fun Y ↦ torusPower Y a / torusPower Y b) = if a = b then 1 else 0 := by
  have ht : (fun Y ↦ torusPower Y a / torusPower Y b) =
      (fun Y ↦ torusPower Y (a-b)) := by
    funext Y
    simp only [torusPower,Pi.sub_apply,prod_div_distrib,zpow_sub₀ (Y.nz _)]
  rw [ht]
  split
  · subst b
    rw [sub_self,ct_zero]
  exact ct_nonzero (sub_ne_zero.mpr ‹_›)
end

section
/-! ## Pairing with the dual compact character -/

open CompactWeights

/-- Character of the dual of the simple compact type of highest weight L. -/
def dualCharacter (L : Multiset ℤ) (Y : Torus q) : ℂ :=
  ∑ b ∈ box q L, (Module.finrank ℂ ((typeOf q L).weight b) : ℂ) / torusPower Y b

/-- The dual compact Weyl denominator, with the integral shift and
the sign of the longest permutation. -/
def denominator (Y : Torus q) : ℂ :=
  ∏ i, ∏ j > i, (1 - Y.y i / Y.y j) / (-Y.y i)

theorem cancel (Y : Torus q) : kostant Y * denominator Y = 1 := by
  unfold kostant denominator
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro j hj
  have h := dist_div Y i j (mem_Ioi.mp hj).ne
  have hn := Y.nz i
  field_simp

def pairWith (L : Multiset ℤ) (q : ℕ) : (Torus q → ℂ) →ₗ[ℂ] ℂ :=
  (ct q).comp (LinearMap.mulRight ℂ (fun Y ↦ denominator Y * dualCharacter L Y))

theorem pairing (L : Multiset ℤ) (hl : L.card = q) (a : Fin q → ℤ) :
    pairWith L q (fun Y ↦ torusPower Y a * kostant Y) = K q L (enum a) := by
  let T := fun (b : Fin q → ℤ) (Y : Torus q) ↦ torusPower Y a / torusPower Y b
  have h : (fun Y ↦ torusPower Y a * kostant Y * (denominator Y * dualCharacter L Y)) =
      ∑ b ∈ box q L, K q L (enum b) • T b := by
    funext Y
    rw [← mul_assoc,mul_assoc _ (kostant _),cancel,mul_one,dualCharacter,
      Finset.mul_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro b _
    rw [Pi.smul_apply,smul_eq_mul,multiplicity]
    unfold T
    ring
  change ct q (fun Y ↦ torusPower Y a * kostant Y * (denominator Y * dualCharacter L Y)) = _
  rw [h,map_sum]
  simp only [map_smul,smul_eq_mul,T,quotient]
  by_cases ha : a ∈ box q L
  · rw [sum_eq_single_of_mem a ha]
    · simp
    exact fun b _ hb ↦ by simp [Ne.symm hb]
  have hz : K q L (enum a) = 0 := by
    by_contra he
    exact ha (in_box hl a he)
  rw [hz]
  apply sum_eq_zero
  intro b hb
  have hn : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
  simp [hn]

def weyl (q : ℕ) : Weyl q :=
  ⟨K q,triangular q,fun L ↦ pairWith L q,pairing⟩
end

end Contours
end

end Upq.Aq.Pf

end
