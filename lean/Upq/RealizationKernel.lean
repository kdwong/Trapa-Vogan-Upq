import Upq.Realization

/-! # The radical of the compact opposition form -/

noncomputable section
open ClassicalFPP Finset
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Angular.Weight n} {C : Picture G T γ} {L : Space n}

theorem Picture.Represents.vanish {S : L.V →ₗ[ℂ] T.V} {x : L.V}
    (h : C.Represents S x) (hc : C.Reciprocity) (hl : L.Rational) :
    x = 0 ↔ S = 0 := by
  constructor
  · intro hx
    exact Picture.zero_trace ((hc.pairing L hl S S x x h h).trans (by rw [hx,inner_zero_left]))
  · intro he
    apply ext_inner_right ℂ
    intro v
    rw [← h.2.2,he,LinearMap.zero_apply,map_zero,inner_zero_left]

namespace Angular.Order.Realization
variable {A : Order n} (F : A.Realization)

theorem kernel (v : F.T.V) : F.J v = 0 ↔ F.Y.map v = 0 := by
  have he (u : F.T.V) :
      F.C.metric u (F.J v) = F.H.toForm (F.Y.map u) (F.Y.map v) := F.comparison u v
  constructor
  · intro h
    apply F.nd.2
    intro w
    obtain ⟨u,rfl⟩ := F.Y.onto w
    rw [← he,h,map_zero]
  · intro h
    by_contra hn
    have hp := F.C.positive _ hn
    rw [he,h,map_zero,Complex.zero_re] at hp
    exact lt_irrefl _ hp

theorem radical (hl : L.Rational) {S : L.V →ₗ[ℂ] F.T.V} {x : L.V}
    (hs : F.C.Represents S x) : A.H L x = 0 ↔ F.Y.map.comp S = 0 := by
  rw [Order.H,Order.operator_eq,(F.onWeights L hl _ _ hs).vanish F.reciprocity hl]
  simp only [LinearMap.ext_iff,LinearMap.comp_apply,LinearMap.zero_apply,F.kernel]

end Angular.Order.Realization
end Upq
