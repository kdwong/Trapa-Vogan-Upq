import ClassicalFPP.SectionFiveLowestWeight
import Upq.Aq.Virtual
import Upq.CompactPieri
import Upq.BlockWeights
import Upq.OppositionForm

/-! # Convex inequalities for weights dominated by the highest weight -/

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

theorem enum_total (a : Fin n → ℤ) : (enum a).sum = ∑ i, a i := rfl

theorem inequalities (h : Dominated a b) (ha : Antitone a) (he : ∑ i, a i = ∑ i, b i) :
    (∀ t, tail (enum a) t ≤ tail (enum b) t) ∧
      (enum a = enum b ∨ energy (enum a) < energy (enum b)) := by
  constructor
  · intro t
    rw [tail,tail,enum_map,enum_map,enum_total,enum_total]
    exact h.positive_part ha t
  by_cases hab : a = b
  · exact .inl (congrArg enum hab)
  right
  rw [energy,energy,enum_map,enum_map,enum_total,enum_total]
  exact h.strict ha he hab
end

/-! ## The multiplicity of a torus weight in an irreducible compact type -/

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

def typeOf (n : ℕ) (L : Multiset ℤ) : Space n :=
  (Space.External.simple (domRow.anti n L)).choose

theorem simple (n : ℕ) (L : Multiset ℤ) : (typeOf n L).Simple (domRow n L) :=
  (Space.External.simple (domRow.anti n L)).choose_spec

def K (n : ℕ) (L E : Multiset ℤ) : ℂ :=
  (Module.finrank ℂ ((typeOf n L).weight (domRow n E)) : ℂ)

theorem highest (n : ℕ) (L : Multiset ℤ) : K n L L = 1 := by
  rw [K,Space.External.highestLine (simple n L),Nat.cast_one]

theorem support (hl : L.card = n) (he : E.card = n) (hk : K n L E ≠ 0) :
    E.sum = L.sum ∧ (∀ t, tail E t ≤ tail L t) ∧ (E = L ∨ energy E < energy L) := by
  have hp : 0 < Module.finrank ℂ ((typeOf n L).weight (domRow n E)) :=
    Nat.pos_of_ne_zero fun h ↦ hk (by rw [K,h,Nat.cast_zero])
  have := Module.finrank_pos_iff.mp hp
  obtain ⟨v,hv⟩ := exists_ne (0 : (typeOf n L).weight (domRow n E))
  have hn : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have ht := total (simple n L) v.property hn
  have hd : Dominated (domRow n E) (domRow n L) :=
    Space.External.dominance (simple n L) v.property hn
  have hc := inequalities hd (domRow.anti n E) ht
  rw [domRow.rearrange he,domRow.rearrange hl] at hc
  refine ⟨?_,hc⟩
  rwa [← enum_total,← enum_total,domRow.rearrange he,domRow.rearrange hl] at ht

theorem triangular (n : ℕ) : Triangular (K n) n :=
  ⟨fun L _ ↦ highest n L,fun _ _ hl he hk ↦ (support hl he hk).2⟩

theorem central (n : ℕ) (L E : Multiset ℤ)
    (hl : L.card = n) (he : E.card = n) (hk : K n L E ≠ 0) :
    E.sum = L.sum := (support hl he hk).1

end CompactWeights
end Upq.Aq.Pf

end
