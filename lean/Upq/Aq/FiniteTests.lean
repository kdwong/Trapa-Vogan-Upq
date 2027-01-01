import Upq.Aq.ThetaClassification

/-! # A finite set of compact tests at a fixed integral infinitesimal character -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Pf
variable {p q : ℕ} {G : UnitaryPair p q} {L : Multiset ℤ}

private theorem partial_bound {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i, 0 ≤ f i) (P : ι → Prop) [DecidablePred P] :
    0 ≤ (∑ i, if P i then f i else 0) ∧ (∑ i, if P i then f i else 0) ≤ ∑ i, f i :=
  ⟨sum_nonneg fun i _ ↦ by split; exacts [h i,le_rfl],
   sum_le_sum fun i _ ↦ by split; exacts [le_rfl,h i]⟩

variable {d : UnitaryBlockDatum p q}

theorem radical_bound (hd : d.IsValid) (k : Fin d.length) :
    |d.rhoRadical k| ≤ (p:ℝ)+q ∧ ∀ b, |d.noncompactShift b k| ≤ (p:ℝ)+q := by
  let t := fun j ↦ ((d.block j).topSize:ℝ)
  let b := fun j ↦ ((d.block j).bottomSize:ℝ)
  have ht : ∑ j, t j = (p:ℝ) := by
    unfold t
    exact_mod_cast Blocks.size_sum d.topBlock (fun j ↦ (d.block j).topSize) hd.2.2.1
  have hb : ∑ j, b j = (q:ℝ) := by
    unfold b
    exact_mod_cast Blocks.size_sum d.bottomBlock (fun j ↦ (d.block j).bottomSize) hd.2.2.2.1
  have h (f : Fin d.length → ℝ) (hf : ∀ j, 0 ≤ f j) :
      |(∑ j, if j < k then f j else 0) - ∑ j, if k < j then f j else 0| ≤ ∑ j, f j := by
    obtain ⟨l,u⟩ := partial_bound f hf (· < k)
    obtain ⟨a,b⟩ := partial_bound f hf (k < ·)
    rw [abs_le]
    constructor <;> linarith
  constructor
  · have hv := h (fun j ↦ t j + b j) (by intro j; unfold t b; positivity)
    rw [sum_add_distrib,ht,hb,abs_le] at hv
    rw [UnitaryBlockDatum.rhoRadical,abs_le]
    unfold t b at hv
    constructor <;> linarith [hv.1,hv.2]
  intro a
  cases a
  · exact (h t (by intro i; unfold t; positivity)).trans (by rw [ht]; simp)
  exact (h b (by intro i; unfold b; positivity)).trans (by rw [hb]; simp)

private theorem lowest_bound (hd : d.IsValid) (hh : (Blocks.unordered d).Coordinates (p+q) L)
    {a b : ℤ} (hl : ∀ x ∈ L, a ≤ x) (hu : ∀ x ∈ L, x ≤ b) (k : Fin d.length) :
    let f := d.block k
    ∀ z : ℝ, z = f.content - d.rhoRadical k + f.orientationOffset + d.noncompactShift true k ∨
      z = f.content - d.rhoRadical k - f.orientationOffset + d.noncompactShift false k →
      ((a-3*(p+q:ℤ)-1:ℤ):ℝ) ≤ z ∧ z ≤ ((b+3*(p+q:ℤ)+2:ℤ):ℝ) := by
  have hm : d.block k ∈ Blocks.unordered d := by simp [Blocks.unordered,List.mem_ofFn]
  obtain ⟨i,hi,j,hj,lo,up⟩ := hh.bracket hm (hd.1 k)
  have lv : (2:ℝ)*a+1-((p:ℝ)+q) ≤ (d.block k).twiceContent := by
    have := hl i hi
    exact_mod_cast (show 2*a+1-((p:ℤ)+q) ≤ (d.block k).twiceContent by omega)
  have uv : ((d.block k).twiceContent:ℝ) ≤ 2*b+1-((p:ℝ)+q) := by
    have := hu j hj
    exact_mod_cast (show (d.block k).twiceContent ≤ 2*b+1-((p:ℤ)+q) by omega)
  have ho : |(d.block k).orientationOffset| ≤ 1 := by
    unfold UnitaryBlock.orientationOffset
    split <;> norm_num
  obtain ⟨hr,hs⟩ := radical_bound hd k
  have h₁ := hs true
  have h₂ := hs false
  simp only [abs_le] at hr ho h₁ h₂
  dsimp only
  rintro z (rfl|rfl) <;> unfold UnitaryBlock.content <;> push_cast <;>
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p,Nat.cast_nonneg (α := ℝ) q]

/-- Every simple module in the given integral central character has at
least one compact type in this finite set. -/
theorem finite_tests (p q : ℕ) (L : Multiset ℤ) :
    ∃ S : Finset (Dominant p q), ∀ {G : UnitaryPair p q} {X : Representations.{0} G.pair},
      X.IsHarishChandra → X.IsIrreducible → Spectrum G X L →
        ∃ μ ∈ S, G.Occurs X μ := by
  obtain ⟨a,ha⟩ := L.finite_toSet.bddBelow
  obtain ⟨b,hb⟩ := L.finite_toSet.bddAbove
  let u := a-3*(p+q:ℤ)-1
  let v := b+3*(p+q:ℤ)+2
  let E := (fun i : ℤ ↦ (i:ℝ)) '' Set.Icc u v
  have hf : E.Finite := (Set.finite_Icc u v).image _
  have hp (n : ℕ) : (Set.univ.pi (fun _ : Fin n ↦ E)).Finite :=
    Set.Finite.pi (fun _ ↦ hf)
  let f := fun μ : Dominant p q ↦ (μ.val.top,μ.val.bottom)
  have hi : Function.Injective f := by
    rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨a,b⟩,hy⟩ he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  let S := ((hp p).prod (hp q)).preimage (hi.injOn)
  refine ⟨S.toFinset,?_⟩
  intro G X hc hs he
  obtain ⟨D,⟨_,d,hd,rfl,⟨μ,hμ,hm⟩,_⟩,hD⟩ := External.labels hc hs he
  have h := lowest_bound hd hD (a := a) (b := b) (fun _ h ↦ ha h) (fun _ h ↦ hb h)
  refine ⟨μ,S.mem_toFinset.mpr ?_,hm.1⟩
  change (μ.val.top,μ.val.bottom) ∈ _ ×ˢ _
  rw [hμ]
  constructor
  · intro i _
    obtain ⟨t,ht⟩ := hd.2.2.2.2.2.2.2.2.1 i
    have h₁ := h (d.topBlock i) (d.lowestWeight.top i) (.inl rfl)
    rw [ht] at h₁
    exact ⟨t,by exact_mod_cast h₁,ht.symm⟩
  intro i _
  obtain ⟨t,ht⟩ := hd.2.2.2.2.2.2.2.2.2 i
  have h₁ := h (d.bottomBlock i) (d.lowestWeight.bottom i) (.inr rfl)
  rw [ht] at h₁
  exact ⟨t,by exact_mod_cast h₁,ht.symm⟩

end Upq.Aq.Pf
end
