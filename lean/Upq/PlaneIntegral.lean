import Upq.Evaluation
import Upq.ExchangeIntegral
import Upq.WeightSpectrum

/-! # The rank-one integral and the angular exchange

The cleared beta integral is the unnormalized calculation in Garrett,
Intertwinings among principal series of SL₂(ℂ), §2, pp. 3–5. The Weyl
permutation is included in the compact identification. The equation
is written relative to the coefficient of the extremal monomial. -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq.Picture
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {γ : Angular.Weight n} (C : Picture G T γ)

/-- The matrix coefficient of the compact integral on each two-dimensional
coordinate plane. At a singular parameter the equality is the continuation
of the cleared meromorphic identity. -/
structure PlaneIntegral (J : Module.End ℂ T.V) (c : Order.Crossing n) : Prop where
  compact : Compact.Intertwines (G.units T) (G.units T) J
  beta : ∀ (L : Space n), L.Rational → ∀ S x, C.Represents S x →
    ∀ l, L.String γ c.i c.j l x →
    ∃ y : ℝ, y * rising (c.x + Space.diff γ c.i c.j / 2 + 1) l =
      betaSum (Space.diff γ c.i c.j) l c.x ∧ ∀ v, C.ev (J (S v)) = (y : ℂ) * C.ev (S v)

variable {C} {J : Module.End ℂ T.V} {c : Order.Crossing n}

theorem PlaneIntegral.on_string (h : C.PlaneIntegral J c) (ht : 0 ≤ c.x)
    {L : Space n} (hl : L.Rational) {S : L.V →ₗ[ℂ] T.V} {x : L.V} (hs : C.Represents S x)
    {l : ℕ} (hx : L.String γ c.i c.j l x) :
    C.Represents (J.comp S) (L.exchange γ c.i c.j c.x x) := by
  obtain ⟨y,hy,he⟩ := h.beta L hl S x hs l hx
  refine ⟨hs.1.comp h.compact,hl.exchange_stable _ _ _ hx.1,?_⟩
  intro v
  rw [LinearMap.comp_apply,he,beta_normalize _ _ ht hy,hs.2.2,hx.exchange,inner_smul_left,
    Complex.conj_ofReal]

theorem Reciprocity.exchange_of_strings (hc : C.Reciprocity)
    {T' : Representations.{0} G.pair} {B : Picture G T' γ} {i j : Fin n} {t : ℝ}
    {K : T.V →ₗ[ℂ] T'.V} (hne : i ≠ j) {L : Space n} (hl : L.Rational)
    (h : ∀ {R : L.V →ₗ[ℂ] T.V} {v : L.V}, C.Represents R v → ∀ {l}, L.String γ i j l v →
      B.Represents (K.comp R) (L.exchange γ i j t v))
    {S : L.V →ₗ[ℂ] T.V} {x : L.V} (hs : C.Represents S x) :
    B.Represents (K.comp S) (L.exchange γ i j t x) := by
  obtain ⟨v,hv,hk⟩ := hl.strings hne hs.2.1
  choose l hl' using hk
  choose R hr using fun k ↦ hc.lift L hl _ (hl' k).1
  have he := Represents.sum hr
  rw [hv] at he
  have heq : K.comp (∑ i, R i) = ∑ i, K.comp (R i) :=
    map_sum (LinearMap.compRight ℂ K) R _
  rw [← hv,map_sum,hc.unique hl hs he,heq]
  exact Represents.sum (fun k ↦ h (hr k) (hl' k))

theorem PlaneIntegral.factor (h : C.PlaneIntegral J c) (hc : C.Reciprocity)
    (hne : c.i ≠ c.j) (ht : 0 ≤ c.x) : C.Factors J c :=
  fun _ hl _ _ hs ↦ hc.exchange_of_strings hne hl (fun {_ _} hr {_} hx ↦ h.on_string ht hl hr hx) hs

end Upq.Picture
