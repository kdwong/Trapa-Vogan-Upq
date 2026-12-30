import Upq.LowerDifferential

/-! # Evaluation on the paired circles and the Riesz correspondence -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq.Picture
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {γ : Angular.Weight n} {ev : T.V →ₗ[ℂ] ℂ} {a : Axes p n}
  {L : Space n} (hc : a.CompactInduction (G.units T) γ ev)

include hc

theorem riesz_eval (hl : L.Rational) (S : L.V →ₗ[ℂ] T.V) (hs : LowerMap L (G.units T) S) :
    ∃ x, LowerMap L (G.units T) S ∧ x ∈ L.weight γ ∧ ∀ v, ev (S v) = ⟪x,v⟫_ℂ := by
  let x := (InnerProductSpace.toDual ℂ L.V).symm
    (LinearMap.toContinuousLinearMap (ev.comp S))
  have he (v) : ev (S v) = ⟪x,v⟫_ℂ := by
    unfold x
    exact (InnerProductSpace.toDual_symm_apply (x := v) (y := LinearMap.toContinuousLinearMap (ev.comp S))).symm
  refine ⟨x,hs,?_,he⟩
  intro i
  apply ext_inner_right ℂ
  intro v
  have h := hc.1.1 i (S v)
  rw [Axes.H,Axes.D,hs.fixed,zero_add,hs.equiv,he,he] at h
  rw [hl.hermitian,h,inner_smul_left,map_intCast]

theorem lift_eval (hl : L.Rational) (x : L.V) (hx : x ∈ L.weight γ) :
    ∃ S, LowerMap L (G.units T) S ∧ x ∈ L.weight γ ∧ ∀ v, ev (S v) = ⟪x,v⟫_ℂ := by
  have he : a.Levi (L.inflate p) γ (innerₛₗ ℂ x) := by
    constructor
    · intro i v
      change ⟪x,(0 : Module.End ℂ L.V) v + L.E i i v⟫_ℂ = (γ i : ℂ) * ⟪x,v⟫_ℂ
      rw [LinearMap.zero_apply,zero_add,← hl.hermitian,hx,inner_smul_left,map_intCast]
    · intro k l v
      exact (innerₛₗ ℂ x).map_zero
  obtain ⟨S,hS,hf⟩ := (hc.2 L.V _ (Space.inflate_rational hl p) _ he).exists
  exact ⟨S,hS,hx,fun v ↦ LinearMap.congr_fun hf v⟩

omit hc in
theorem riesz {C : Picture G T γ} (h : a.CompactInduction (G.units T) γ C.ev)
    (hl : L.Rational) (S : L.V →ₗ[ℂ] T.V) (hs : LowerMap L (G.units T) S) :
    ∃ x, C.Represents S x :=
  riesz_eval h hl S hs

omit hc in
theorem lift {C : Picture G T γ} (h : a.CompactInduction (G.units T) γ C.ev)
    (hl : L.Rational) (x : L.V) (hx : x ∈ L.weight γ) :
    ∃ S, C.Represents S x :=
  lift_eval h hl x hx

end Upq.Picture
