import Upq.Aq.GreatestEntry
import Upq.PrependRow
import Upq.Requests

/-! # Vanishing away from the tuple of passed rows -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}
variable {I J : Indices d n} {x : (L.power d).V}

/-- Number of passed rows before position `p`. -/
def passedBefore (I : Indices d n) (p : Fin n) := (univ.filter fun i ↦ I i < p).card

/-- The slot tested at position `p` by the greedy rule. -/
def testAt (I : Indices d n) (a : ℤ) (p : Fin n) : ℤ := a + p.val - passedBefore I p

structure Marked (I : Indices d n) (a : ℤ) (u v : Weight n) : Prop where
  ordered : StrictMono I
  take : ∀ p, p ∉ Set.range I → u p = testAt I a p
  pass : ∀ p ∈ Set.range I, u p ≠ testAt I a p ∧ v p ≠ testAt I a p

theorem passedBefore_self (hi : StrictMono I) (k : Fin d) : passedBefore I (I k) = k.val := by
  unfold passedBefore
  rw [show univ.filter (fun i ↦ I i < I k) = Iio k from by ext; simp [hi.lt_iff_lt],
    Fin.card_Iio]

namespace Order

def times (a : ℤ) (i : Fin d) : ℝ := a - i.val

theorem diagonal_zero (a : ℤ) (u : Weight n) (J : Indices d n) (k : Fin d) :
    diagonalFactor u J (times a) k = 0 ↔ u (J k) = a + (J k).val - k.val := by
  unfold diagonalFactor times
  rw [Complex.ofReal_sub,Complex.ofReal_intCast,Complex.ofReal_natCast,
    show (a:ℂ) - k.val - u (J k) + (J k).val = ((a:ℂ)+(J k).val-k.val) - u (J k) by ring,
    sub_eq_zero,eq_comm]
  norm_cast

theorem product_zero (hm : Marked I a u v) (hj : StrictMono J) (hle : J ≤ I) (hne : J ≠ I) :
    ∏ i, diagonalFactor u J (times a) i = 0 := by
  let s := univ.filter fun k ↦ J k ≠ I k
  have hs : s.Nonempty := by
    by_contra h
    apply hne
    funext k
    by_contra h'
    exact h ⟨k,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  let k := s.min' hs
  have hk : J k < I k := lt_of_le_of_ne (hle k) (mem_filter.mp (s.min'_mem hs)).2
  have he (i) (hi : i < k) : J i = I i := by
    by_contra h
    exact hi.not_ge (s.min'_le i (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hp (i) : I i < J k ↔ i < k := by
    refine ⟨fun e ↦ hm.ordered.lt_iff_lt.mp (e.trans hk),fun hi ↦ ?_⟩
    rw [← he i hi]
    exact hj hi
  have hn : J k ∉ Set.range I := by
    rintro ⟨j,hj'⟩
    exact ((hp j).mpr (hm.ordered.lt_iff_lt.mp (hj' ▸ hk : I j < I k))).ne hj'
  have hc : passedBefore I (J k) = k.val := by
    unfold passedBefore
    rw [show univ.filter (fun i ↦ I i < J k) = Iio k by ext; simp [hp],Fin.card_Iio]
  apply prod_eq_zero (mem_univ k)
  rw [diagonal_zero,hm.take _ hn,testAt,hc]

theorem product_nonzero (hi : StrictMono I)
    (h : ∀ p ∈ Set.range I, u p ≠ testAt I a p) :
    ∏ i, diagonalFactor u I (times a) i ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ e ↦ h (I i) ⟨i,rfl⟩ ?_
  rw [testAt,passedBefore_self hi]
  exact (diagonal_zero a u I i).mp e

/-! ## The nonzero coefficient in Lemma 15.1 -/

theorem match_entry {y z : (L.power d).V} (hy : L.Signed (d := d) (-1) y)
    (hz : L.Signed (d := d) (-1) z) (c b : ℂ)
    (h : ∀ j : Indices d n, StrictMono j → L.entry j y ≠ 0 → c • L.entry j z = b • L.entry j y) :
    c * ⟪y,z⟫_ℂ = b * ⟪y,y⟫_ℂ := by
  rw [L.power_inner,L.power_inner,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases he : L.entry j y = 0
  · simp [he]
  obtain ⟨σ,hσ,hn⟩ := hy.sort_entry he
  have e := h _ hσ hn
  rw [← L.entry_shuffle,← L.entry_shuffle,hy.permuted,hz.permuted,map_smul,map_smul] at e
  rw [← inner_smul_right,← inner_smul_right]
  rcases parity_cases σ with ht|ht <;> simp [ht] at e <;> rw [e]

theorem exterior_coefficient (ha : A.Presents D) (he : A.Endpoints u v) (hm : Marked I a u v)
    (hl : L.Simple (A.γ - boxes I)) (hx : x ∈ (L.power d).weight A.γ)
    (hs : L.Signed (d := d) (-1) x) (hk : ∀ p q, p < q → (L.power d).E p q x = 0)
    (hn : x ≠ 0) :
    ⟪x,A.fused L a (-1) d x⟫_ℂ ≠ 0 := by
  let f := fun w ↦ A.angularOrder.lines L w (times (d := d) a) x
  let c := fun w ↦ ∏ i, diagonalFactor w I (times a) i
  have hdiag (w : Weight n) : L.entry I (f w) = c w • L.entry I x :=
    A.diagonal_lines w _ hk hm.ordered
  have hal (w) : L.Signed (d := d) (-1) (f w) := by
    have h : A.angularOrder.LinearExchange w := arbitrary_exchange (A := A.angularOrder) ha.2.1 w
    exact h.alternating hl.rational hx hs a
  have hm' : c u * ⟪f u,f v⟫_ℂ = c v * ⟪f u,f u⟫_ℂ := by
    apply match_entry (hal u) (hal v)
    intro j hj hj'
    have h₀ := A.diagonal_lines u (times a) hk hj
    have hne : L.entry j x ≠ 0 := by
      intro e
      rw [e,smul_zero] at h₀
      exact hj' h₀
    have eq : j = I := by
      by_contra h
      rw [product_zero hm hj (entry_le hl hm.ordered hx hj hne) h,zero_smul] at h₀
      exact hj' h₀
    rw [eq,hdiag,hdiag,smul_comm]
  have hn₁ : c u ≠ 0 := product_nonzero hm.ordered (fun p h ↦ (hm.pass p h).1)
  have hn₂ : c v ≠ 0 := product_nonzero hm.ordered (fun p h ↦ (hm.pass p h).2)
  have hne : f u ≠ 0 := by
    intro e
    have hu := hdiag u
    rw [e,map_zero] at hu
    exact smul_ne_zero hn₁ (greatest_entry hl ha.2.1 hm.ordered hx hs hk hn) hu.symm
  rw [compression ha he hl.rational hx hs hk]
  change ⟪f u,f v⟫_ℂ ≠ 0
  intro h
  rw [h,mul_zero] at hm'
  exact mul_ne_zero hn₂ (inner_self_ne_zero.mpr hne) hm'.symm

end Order

/-! ## Aligning the two lists of a chain in angular order -/

def skipFirst (I : Indices d n) : Indices d (n+1) := Fin.succ ∘ I
def keepFirst (I : Indices d n) : Indices (d+1) (n+1) :=
  Fin.cons (α := fun _ ↦ Fin (n+1)) 0 (skipFirst I)

@[simp] theorem skipFirst_zero : 0 ∉ Set.range (skipFirst I) := by simp [skipFirst]
@[simp] theorem skipFirst_succ (p : Fin n) :
    p.succ ∈ Set.range (skipFirst I) ↔ p ∈ Set.range I := by simp [skipFirst,Set.mem_range]
@[simp] theorem keepFirst_zero : 0 ∈ Set.range (keepFirst I) := ⟨0,by simp [keepFirst]⟩
@[simp] theorem keepFirst_succ (p : Fin n) :
    p.succ ∈ Set.range (keepFirst I) ↔ p ∈ Set.range I := by
  simp [Set.mem_range,keepFirst,skipFirst]

@[simp] theorem testAt_first (J : Indices d (n+1)) (a : ℤ) :
    testAt J a 0 = a := by simp [testAt,passedBefore]

theorem testAt_skip (I : Indices d n) (a : ℤ) (p : Fin n) :
    testAt (skipFirst I) a p.succ = testAt I (a+1) p := by
  simp only [testAt,passedBefore,skipFirst,Function.comp_apply,Fin.succ_lt_succ_iff,Fin.val_succ]
  omega

theorem testAt_keep (I : Indices d n) (a : ℤ) (p : Fin n) :
    testAt (keepFirst I) a p.succ = testAt I a p := by
  have h : (passedBefore (keepFirst I) p.succ : ℤ) = 1 + (passedBefore I p : ℤ) := by
    rw [passedBefore,passedBefore,← sum_boole,← sum_boole,Fin.sum_univ_succ]
    simp [keepFirst,skipFirst]
  rw [testAt,h,testAt,Fin.val_succ]
  omega

theorem Marked.skip (h : Marked I (a+1) u v) (b : ℤ) :
    Marked (skipFirst I) a (frontWeight u a) (frontWeight v b) := by
  refine ⟨Fin.strictMono_succ.comp h.ordered,?_,?_⟩
  · intro p
    induction p using Fin.cases
    · simp
    · simp only [front_old,testAt_skip,skipFirst_succ]
      exact h.take _
  · intro p
    induction p using Fin.cases
    · exact fun h ↦ False.elim (skipFirst_zero h)
    · simp only [front_old,testAt_skip,skipFirst_succ]
      exact h.pass _

theorem Marked.keep (h : Marked I a u v) {b c : ℤ} (hb : b ≠ a) (hc : c ≠ a) :
    Marked (keepFirst I) a (frontWeight u b) (frontWeight v c) := by
  constructor
  · intro i j e
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact False.elim ((lt_irrefl _) e)
    · simp [keepFirst,skipFirst]
    · exact False.elim ((Fin.not_lt_zero _) e)
    · simp only [keepFirst,Fin.cons_succ,skipFirst,Function.comp_apply,Fin.succ_lt_succ_iff]
      exact h.ordered (Fin.succ_lt_succ_iff.mp e)
  · intro p
    induction p using Fin.cases
    · exact fun h ↦ False.elim (h keepFirst_zero)
    · simp only [front_old,testAt_keep,keepFirst_succ]
      exact h.take _
  · intro p
    induction p using Fin.cases
    · simp [hb,hc]
    · simp only [front_old,testAt_keep,keepFirst_succ]
      exact h.pass _

def increased (I : Indices d n) (u : Weight n) : Weight n := fun i ↦ u i + 1 - boxes I i

theorem increased_skip (hi : StrictMono I) (a : ℤ) (u : Weight n) :
    increased (skipFirst I) (frontWeight u a) = frontWeight (increased I u) (a+1) := by
  have hj : StrictMono (skipFirst I) := Fin.strictMono_succ.comp hi
  funext i
  induction i using Fin.cases <;>
    simp only [increased,boxes_of_injective hj.injective,boxes_of_injective hi.injective,
      front_zero,front_old,skipFirst_zero,skipFirst_succ,if_false,sub_zero]

theorem increased_keep (hi : StrictMono I) (hj : StrictMono (keepFirst I)) (a : ℤ) (u : Weight n) :
    increased (keepFirst I) (frontWeight u a) = frontWeight (increased I u) a := by
  funext i
  induction i using Fin.cases <;>
    simp only [increased,boxes_of_injective hj.injective,boxes_of_injective hi.injective,
      front_zero,front_old,keepFirst_zero,keepFirst_succ,if_true,add_sub_cancel_right]

end Upq.Angular

end
