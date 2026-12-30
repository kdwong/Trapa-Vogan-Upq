import Upq.LowestImage

/-! # Lemma 7.1. From the lowest type to every compact multiplicity -/

noncomputable section
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {D : Rows} {L : Space n} {t : ℝ}

theorem fixes_highest (ha : A.Presents D) (hl : L.Rational) {x : L.V}
    (hx : x ∈ L.weight A.γ) (hk : ∀ i j, i < j → L.E i j x = 0) :
    A.H L x = x := by
  rw [Order.H,Order.operator_eq]
  exact Space.highest_product hl ha.2.1 hx hk A.word (fun c hc ↦ (A.regular ha c hc).1)

theorem CoversHighest.regular (h : A.CoversHighest t) (ha : A.Presents D)
    (hl : L.Rational) : A.Regular L t := by
  obtain ⟨F⟩ := realize ha
  obtain ⟨U,hu⟩ := Space.External.simple ha.2.1
  obtain ⟨x,hx,hn,hk⟩ := hu.highest
  obtain ⟨S,hs⟩ := F.of_vector hu.rational hx
  have hS : S ≠ 0 := by
    rw [ne_eq,← (hs.vanish hu.rational),fixes_highest ha hu.rational hx hk]
    exact hn
  have hv : ∃ v, S v ≠ 0 := by
    by_contra! h0
    exact hS (LinearMap.ext h0)
  obtain ⟨v,hv⟩ := hv
  have hm : S v ∈ Aux.covered F.E t := by
    refine ⟨fun i j ↦ hs.lower.fixed i j v,fun i ↦ ?_⟩
    convert Realization.lowest_tensor h hu hk hs (U.insertAt i v) using 1
    funext j
    rw [Space.insert_apply,Aux.atIndex]
    split <;> simp
  exact F.regular_of_covered hm hv hl

end Upq.Angular.Order
