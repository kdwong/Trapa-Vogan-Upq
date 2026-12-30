import Upq.CompactPicture

/-! # Iterating elementary compact intertwiners -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq.Picture
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {γ : Angular.Weight n} (C : Picture G T γ)
  {L : Space n} {J K : Module.End ℂ T.V}

def OnWeights (J : Module.End ℂ T.V) (w : List (Order.Crossing n)) : Prop :=
  ∀ (L : Space n), L.Rational → ∀ S x, C.Represents S x →
    C.Represents (J.comp S) (L.product γ w x)

variable {C} {w : List (Order.Crossing n)}

theorem trivial : C.OnWeights 1 [] := fun _ _ _ _ h ↦ h

theorem OnWeights.step (h : C.OnWeights K w) {c : Order.Crossing n} (hj : C.Factors J c) :
    C.OnWeights (K*J) (c::w) := fun L hl S x hs ↦ h L hl _ _ (hj L hl S x hs)

theorem OnWeights.identity (h : C.OnWeights K w) (hj : C.OnWeights J []) :
    C.OnWeights (K*J) w := fun L hl S x hs ↦ h L hl _ _ (hj L hl S x hs)

theorem OnWeights.trace (h : C.OnWeights J w) (hc : C.Reciprocity)
    (hl : L.Rational) {S R : L.V →ₗ[ℂ] T.V} {x y : L.V}
    (hs : C.Represents S x) (hr : C.Represents R y) :
    tracePair L (C.Pair J) S R = ⟪L.product γ w y,x⟫_ℂ :=
  (C.trace_pair J S R).trans (hc.pairing L hl _ _ _ _ hs (h L hl R y hr))

theorem OnWeights.test {A : Order n} (h : C.OnWeights J A.word) (hc : C.Reciprocity)
    (hl : L.Rational) :
    TraceNonnegative L (G.units T) (C.Pair J) ↔ A.AtCharacter L γ := by
  constructor
  · intro ht x hx
    obtain ⟨S,hs⟩ := hc.lift L hl x hx
    rw [← h.trace hc hl hs hs]
    exact ht S hs.1
  · intro ht S hs
    obtain ⟨x,hx⟩ := hc.riesz L hl S hs
    rw [h.trace hc hl hx hx]
    exact ht _ hx.2.1

theorem OnWeights.normalization (h : C.OnWeights J w) (hc : C.Reciprocity)
    (hl : L.Simple γ) (hw : ∀ c ∈ w, c.i ≠ c.j) :
    ∃ S, LowerMap L (G.units T) S ∧ 0 < (tracePair L (C.Pair J) S S).re ∧
      (tracePair L (C.Pair J) S S).im = 0 := by
  obtain ⟨x,hx,h0,hk⟩ := hl.highest
  obtain ⟨S,hs⟩ := hc.lift L hl.rational x hx
  refine ⟨S,hs.1,?_⟩
  rw [h.trace hc hl.rational hs hs,Space.highest_product hl.rational hl.dominant hx hk w hw,
    inner_self_eq_norm_sq_to_K]
  change 0 < ((‖x‖ : ℂ)^2).re ∧ ((‖x‖ : ℂ)^2).im = 0
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0),rfl⟩

end Upq.Picture
