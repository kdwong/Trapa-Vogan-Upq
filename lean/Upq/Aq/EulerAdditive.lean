import Upq.Aq.DerivedClasses

/-! # Additivity of the centered Euler characteristic -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q}

theorem EulerClass.sum {D : ℕ → Representations.{0} G.pair} {d : ℕ} {A : Virtual G}
    (h : EulerClass G D d A) :
    ∃ t ≥ d, ∃ B : ℕ → Virtual G, (∀ j, Series G (D j) (B j)) ∧
      (∀ j > t, Subsingleton (D j).V) ∧
      ∀ n ≥ t, A = ∑ j ∈ range (n+1), (-1:ℤ)^(j+d) • B j := by
  obtain ⟨t,ht,B,hB,hz,rfl⟩ := h
  refine ⟨t,ht,B,hB,hz,fun n hn ↦ sum_subset (range_mono (by omega)) ?_⟩
  intro j _ hj
  rw [(hB j).trivial (hz j (by rw [mem_range] at hj; omega)),smul_zero]

theorem EulerClass.unique {D : ℕ → Representations.{0} G.pair} {d : ℕ} {A B : Virtual G}
    (h : EulerClass G D d A) (k : EulerClass G D d B) : A = B := by
  obtain ⟨m,_,X,hX,_,hx⟩ := h.sum
  obtain ⟨n,_,Y,hY,_,hy⟩ := k.sum
  rw [hx (max m n) (le_max_left _ _),hy (max m n) (le_max_right _ _),
    show X = Y from funext fun j ↦ (hX j).unique (hY j)]

theorem Series.middle {X Y Z : Representations.{0} G.pair} {A C : Virtual G}
    {i : Y ⟶ X} {f : X ⟶ Z} (he : (linearMap i).range = (linearMap f).ker)
    (ha : Series G Y A) (hc : Series G Z C) :
    ∃ B, Series G X B ∧ (Subsingleton Y.V → Subsingleton Z.V → Subsingleton X.V) := by
  let r := kernelInclusion i
  let t := cokernelProjection f
  obtain ⟨_,_,_,hu,_⟩ := (ExactPair.kernel _ (cokernelProjection_surjective r)).cut ha
  obtain ⟨_,_,hv,_,_⟩ := (ExactPair.kernel _ (cokernelProjection_surjective f)).cut hc
  refine ⟨_,Series.segment (range_kernelInclusion i) he (ker_cokernelProjection f).symm hu hv,?_⟩
  intro hy hz
  have hi : Function.Injective (linearMap f) := by
    rw [← LinearMap.ker_eq_bot,← he]
    exact LinearMap.range_eq_bot.mpr (LinearMap.ext fun y ↦ by rw [hy.elim y 0,map_zero]; rfl)
  exact hi.subsingleton

namespace EulerClass
variable {E : Type*} [Category E] [Abelian E] [EnoughInjectives E]
  (F : E ⥤ Representations.{0} G.pair) [F.Additive]
  {S : ShortComplex E} {d : ℕ} {U V : Virtual G}

abbrev Derived (Z : E) (j : ℕ) := (F.rightDerived j).obj Z

theorem exact (hs : S.ShortExact) (hU : EulerClass G (Derived F S.X₂) d U)
    (hV : EulerClass G (Derived F S.X₃) d V) :
    EulerClass G (Derived F S.X₁) d (U - V) := by
  obtain ⟨m,hm,A,hA,ha,rfl⟩ := hU
  obtain ⟨n,hn,C,hC,hc,rfl⟩ := hV
  let k := max m n
  obtain ⟨B,D,hB,hb,h₀,hd,hD⟩ := derived_classes F S hs A C k hA hC
    (fun j hj ↦ ha j (by omega)) (fun j hj ↦ hc j (by omega))
  let s := fun j : ℕ ↦ (-1 : ℤ)^(j+d)
  have cancel (t : ℕ) :
      ∑ j ∈ range t, s j • (D j + D (j+1)) = -(s t • D t) := by
    induction t with
    | zero => simp [h₀]
    | succ t ih =>
      rw [sum_range_succ,ih,smul_add,neg_add_cancel_left]
      simp only [s,show t+1+d = t+d+1 by omega,pow_succ,mul_neg_one,
        neg_smul,neg_neg]
  have extend (L : ℕ → Virtual G) (m : ℕ) (hle : m ≤ k)
      (hz : ∀ j > m, L j = 0) :
      ∑ j ∈ range (m+1), s j • L j = ∑ j ∈ range (k+2), s j • L j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [hz _ (by rw [mem_range] at hj; omega),smul_zero]
  refine ⟨k+1,by omega,B,hB,hb,?_⟩
  change (∑ j ∈ range (m+1), s j • A j) - (∑ j ∈ range (n+1), s j • C j) = _
  rw [extend A m (by omega) (fun j hj ↦ (hA j).trivial (ha j hj)),
    extend C n (by omega) (fun j hj ↦ (hC j).trivial (hc j hj)),sub_eq_iff_eq_add]
  have ht := cancel (k+2)
  rw [hd,smul_zero,neg_zero] at ht
  rw [← add_zero (∑ j ∈ range (k+2), s j • A j),← ht,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← smul_add,← smul_add,← add_assoc,← hD]

set_option maxHeartbeats 750000 in
theorem extension (hs : S.ShortExact) (hU : EulerClass G (Derived F S.X₁) d U)
    (hV : EulerClass G (Derived F S.X₃) d V) :
    EulerClass G (Derived F S.X₂) d (U + V) := by
  let _ := HasDerivedCategory.standard E
  let _ := HasDerivedCategory.standard (Representations.{0} G.pair)
  suffices ∃ B, EulerClass G (Derived F S.X₂) d B by
    obtain ⟨B,hB⟩ := this
    rwa [hU.unique (exact F hs hB hV),sub_add_cancel]
  obtain ⟨m,hm,A,hA,ha,_⟩ := hU
  obtain ⟨n,hn,C,hC,hc,_⟩ := hV
  have h (j : ℕ) := Series.middle (G := G)
    ((shortComplex_exact_iff_range _).mp (RightDerived.rightDerived_exact_on_shortExact F S hs j))
    (hA j) (hC j)
  choose B hB hb using h
  exact ⟨_,max m n,hm.trans (le_max_left _ _),B,hB,
    fun j hj ↦ hb j (ha j (by omega)) (hc j (by omega)),rfl⟩

end EulerClass
end Upq.Aq.Pf
end
