import Upq.Realization

/-! # Independence of the product from the path to the opposite parameters -/

noncomputable section
open ClassicalFPP Finset
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Order
variable {n p : ℕ} {A : Order n} {D : Rows} {w : List (Crossing n)}
    {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {C : Picture G T A.γ} {π : Picture.Actions G T}

theorem Picture.Family.route_eq (hf : C.Family A π) (hc : C.Reciprocity)
    (hb : ∀ i, |A.γ i| ≤ ((p-n : ℕ) : ℤ)) (hA : A.Presents D) (ht : T.IsHarishChandra)
    (hs : ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y (dominantLower p hA.2.1))
    (h : Route A.start A.finish w) (hw : ∀ c ∈ w, c.i ≠ c.j ∧ 0 ≤ c.x)
    {L : Space n} (hl : L.Rational) {x y : L.V} (hx : x ∈ L.weight A.γ) (hy : y ∈ L.weight A.γ) :
    ⟪L.product A.γ w x,y⟫_ℂ = ⟪L.product A.γ A.word x,y⟫_ℂ := by
  obtain ⟨Y⟩ := UnitaryPair.some_quotient ht (Picture.occurs hc ht hA.2.1)
  obtain ⟨J,hj,h₁⟩ := hf.pairing hc hb hA
  obtain ⟨K,hk,h₂⟩ := hf.route_pairing hc hb h hw
  obtain ⟨M,hm⟩ := Space.External.simple hA.2.1
  obtain ⟨S,_,hpos,hre⟩ := h₁.normalization hc hm (fun c a ↦ (A.regular hA c a).1)
  have hline := Picture.line hc ht hA.2.1
  obtain ⟨H,_,hh⟩ := Y.normalized ht hs hline hj M S hpos hre
  have hn : H.toForm ≠ 0 := by
    intro he
    simp only [tracePair_apply,hh,he] at hpos
    simp at hpos
  obtain ⟨c,he⟩ := Y.scalar ht hs hline H hn hk
  have he' : ∀ a b, C.Pair K a b = c * C.Pair J a b := fun a b ↦ by rw [he,hh]
  have hc' : c = 1 := by
    obtain ⟨u,hu,hne,hu'⟩ := hm.highest
    obtain ⟨R,hr⟩ := hc.lift M hm.rational u hu
    have e : tracePair M (C.Pair K) R R = c * tracePair M (C.Pair J) R R := by
      simp only [tracePair_apply,he',Finset.mul_sum]
    rw [h₂.trace hc hm.rational hr hr,h₁.trace hc hm.rational hr hr,
      Space.highest_product hm.rational hA.2.1 hu hu' w (fun b a ↦ (hw b a).1),
      Space.highest_product hm.rational hA.2.1 hu hu' _ (fun b a ↦ (A.regular hA b a).1)] at e
    exact mul_right_cancel₀ (mt (inner_self_eq_zero (𝕜 := ℂ)).mp hne)
      (e.symm.trans (one_mul _).symm)
  obtain ⟨R,hr⟩ := hc.lift L hl x hx
  obtain ⟨Q,hq⟩ := hc.lift L hl y hy
  rw [← h₂.trace hc hl hq hr,← h₁.trace hc hl hq hr]
  simp only [tracePair_apply,he',hc',one_mul]

end Upq
