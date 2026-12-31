import ClassicalFPP.SectionFiveLowestWeight
import Upq.Aq.Arrays
import Upq.PermuteTypes
import Upq.CompactPieri
import Upq.CompactTotal
import Upq.OppositionForm

/-! # Dominance and invariance of weights under permutations -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n : ℕ} {L E : Multiset ℤ}
namespace CompactWeights

section
def Dominated (a b : Fin n → ℤ) : Prop := ∀ k, ∑ i ∈ Iic k, a i ≤ ∑ i ∈ Iic k, b i

variable {a b c : Fin n → ℤ}

theorem Dominated.nonneg (h : Dominated a b) (hc : Antitone c) (hp : ∀ i, 0 ≤ c i) :
    ∑ i, c i * a i ≤ ∑ i, c i * b i := by
  rw [← sub_nonneg,← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply SectionFive.weighted_sum_nonneg _ _ hc hp
  rintro (_|j) hj
  · simp [SectionFive.prefixSum]
  have he : (univ.filter fun i : Fin n ↦ i.val < j+1) = Iic (⟨j,hj⟩ : Fin n) := by
    ext i
    simp [Fin.le_def]
  rw [SectionFive.prefixSum,← sum_filter,he,sum_sub_distrib,sub_nonneg]
  exact h _
end

section
/-! ## A comparison of the quadratic weights and all positive parts -/

variable {a b c : Fin n → ℤ}

theorem Dominated.positive_part (h : Dominated a b) (ha : Antitone a) (t : ℤ) :
    ∑ i, max 0 (a i - t) ≤ ∑ i, max 0 (b i - t) := by
  let u := fun i ↦ if t < a i then (1:ℤ) else 0
  have hu : Antitone u := by
    intro i j hij
    have := ha hij
    unfold u
    split_ifs <;> omega
  have hp : ∀ i, 0 ≤ u i := by intro i; unfold u; split <;> omega
  calc
    _ = ∑ i, (u i * a i - u i * t) := by
      refine sum_congr rfl fun i _ ↦ ?_
      unfold u
      split <;> simp only [one_mul,zero_mul] <;> omega
    _ ≤ ∑ i, (u i * b i - u i * t) := by
      rw [sum_sub_distrib,sum_sub_distrib]
      exact sub_le_sub_right (h.nonneg hu hp) _
    _ ≤ _ := by
      refine sum_le_sum fun i _ ↦ ?_
      unfold u
      split <;> simp only [one_mul,zero_mul] <;> omega

theorem Dominated.test (h : Dominated a b) (he : ∑ i, a i = ∑ i, b i) (hc : Antitone c) :
    ∑ i, c i * a i ≤ ∑ i, c i * b i := by
  cases n with
  | zero => simp
  | succ n =>
    let v := c (Fin.last n)
    have hd : Antitone (fun i ↦ c i - v) := fun _ _ hij ↦ sub_le_sub_right (hc hij) _
    have ht := h.nonneg hd (fun i ↦ sub_nonneg.mpr (hc (Fin.le_last i)))
    simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,he,sub_le_sub_iff_right] at ht
    exact ht

theorem Dominated.strict (h : Dominated a b) (ha : Antitone a) (he : ∑ i, a i = ∑ i, b i)
    (hne : a ≠ b) : ∑ i, a i ^ 2 < ∑ i, b i ^ 2 := by
  have ht : ∑ i, a i ^ 2 ≤ ∑ i, a i * b i := by
    simpa only [sq] using h.test he ha
  have hx : (0:ℤ) < ∑ i, (b i - a i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi.symm)⟩
  have hp (i) : (b i - a i)^2 = b i ^ 2 + a i ^ 2 - 2 * (a i * b i) := by ring
  simp only [hp,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at hx
  omega

end

theorem total {V : Space n} {a b : Fin n → ℤ} (hb : V.Simple b)
    {v : V.V} (hv : v ∈ V.weight a) (hn : v ≠ 0) :
    ∑ i, a i = ∑ i, b i := by
  let T := ∑ i, V.E i i
  have h (c : Weight n) {w : V.V} (hw : w ∈ V.weight c) :
      T w = ((∑ i, c i : ℤ) : ℂ) • w := by
    rw [LinearMap.sum_apply,Int.cast_sum,sum_smul]
    exact sum_congr rfl fun i _ ↦ hw i
  have ht : T v = ((∑ i, b i : ℤ) : ℂ) • v := by
    refine LinearMap.eqOn_span (f := T) (g := ((∑ i, b i : ℤ) : ℂ) • LinearMap.id) ?_
      (hb.fixed_sum v)
    rintro w ⟨c,hc,he⟩
    rw [h _ hc,he]
    rfl
  have e := smul_left_injective ℂ hn ((h _ hv).symm.trans ht)
  exact_mod_cast e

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

end CompactWeights
end Upq.Aq.Pf

end
