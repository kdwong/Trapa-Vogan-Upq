import Upq.UnitDirections

/-! # A first zero of a continuous family on a compact set -/

noncomputable section
open Set
namespace Upq.Hermitian
variable {V : Type} [TopologicalSpace V] {S : Set V} {q : ℝ → V → ℝ}

theorem earlier_zero (hc : Continuous (fun p : ℝ × V ↦ q p.1 p.2))
    {t : ℝ} (ht : 0 ≤ t) {v : V} (h₀ : 0 < q 0 v) (h₁ : q t v < 0) :
    ∃ s ∈ Ico 0 t, q s v = 0 := by
  have hc' : Continuous (fun s ↦ q s v) := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht hc'.continuousOn
    (show 0 ∈ Icc (q t v) (q 0 v) from ⟨h₁.le,h₀.le⟩)
  refine ⟨s,⟨hs.1,lt_of_le_of_ne hs.2 ?_⟩,he⟩
  intro h
  subst s
  exact h₁.ne he

theorem first_zero (hs : IsCompact S)
    (hc : Continuous (fun p : ℝ × V ↦ q p.1 p.2)) (h₀ : ∀ v ∈ S, 0 < q 0 v)
    {x : V} (hx : x ∈ S) (h₁ : q 1 x < 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (∀ v ∈ S, 0 ≤ q t v) ∧ ∃ v ∈ S, q t v = 0 := by
  let Z := (Icc (0 : ℝ) 1 ×ˢ S) ∩ {p | q p.1 p.2 ≤ 0}
  have hZ : IsCompact Z := (isCompact_Icc.prod hs).inter_right (isClosed_le hc continuous_const)
  obtain ⟨u,hu,he⟩ := earlier_zero hc zero_le_one (h₀ x hx) h₁
  have hm : (u,x) ∈ Z := ⟨⟨⟨hu.1,hu.2.le⟩,hx⟩,he.le⟩
  obtain ⟨⟨t,v⟩,⟨⟨ht,hv⟩,hq⟩,hmin⟩ := hZ.exists_isMinOn ⟨_,hm⟩ continuous_fst.continuousOn
  change t ∈ Icc 0 1 at ht
  change q t v ≤ 0 at hq
  have hpos : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro h
    subst t
    exact (h₀ v hv).not_ge hq
  have hnon (w : V) (hw : w ∈ S) : 0 ≤ q t w := by
    by_contra! hn
    obtain ⟨s,hss,he'⟩ := earlier_zero hc ht.1 (h₀ w hw) hn
    have hs' : (s,w) ∈ Z := ⟨⟨⟨hss.1,hss.2.le.trans ht.2⟩,hw⟩,he'.le⟩
    exact hss.2.not_ge (hmin hs')
  exact ⟨t,⟨hpos,lt_of_le_of_lt (hmin hm) hu.2⟩,hnon,v,hv,le_antisymm hq (hnon v hv)⟩

end Upq.Hermitian
