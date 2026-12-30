import Upq.SecondAction
import Upq.AdjugateMetric

/-! # The exchange identity with a normalized inverse in the first position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {p q : L.defining.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
theorem crossing_cont (L : Space n) (z : ℝ) {f : ℝ → L.defining.Bundle} (h : Continuous f) :
    Continuous fun t ↦ L.crossingAt z t (f t) :=
  ((continuous_const.sub Complex.continuous_ofReal).smul h).add
    (L.turn.continuous_of_finiteDimensional.comp h)
end Space
namespace Order

theorem adjugate_exchange (ha : A.Presents D) (hl : L.Rational)
    (hp : p ∈ L.defining.defining.weight A.γ) (t z : ℝ) :
    A.adjugate L.defining t (L.crossingAt z t (A.inside L z p)) =
      A.inside L z (L.crossingAt z t (A.adjugate L.defining t p)) := by
  have hc := A.adjugate_cont L.defining (L.crossing_cont z
    (continuous_const (y := A.inside L z p)))
  have hd := (A.inside L z).continuous_of_finiteDimensional.comp
    (L.crossing_cont z (A.adjugate_cont L.defining (continuous_const (y := p))))
  refine A.off_ext hc hd ?_ t
  intro w hw
  obtain ⟨y,hy,rfl⟩ := hw.solve hl.defining hp
  change A.adjugate L.defining w (L.crossingAt z w (A.inside L z (A.P L.defining w y))) =
    A.inside L z (L.crossingAt z w (A.adjugate L.defining w (A.P L.defining w y)))
  rw [← exchange_crossing ha hl w z hy,adjugate_P,adjugate_P,map_smul,map_smul]

def liftStep (A : Order n) (L : Space n) (t z : ℝ) : Module.End ℂ L.defining.Bundle :=
  L.crossingAt z t ∘ₗ A.inside L z

theorem liftStep_weight (A : Order n) (hl : L.Rational)
    (hp : p ∈ L.defining.defining.weight A.γ) (t z : ℝ) :
    A.liftStep L t z p ∈ L.defining.defining.weight A.γ :=
  map_weight _ (L.crossing_equiv z t) (A.inside_weight hl z hp)

theorem liftStep_adjoint (ha : A.Presents D) (hl : L.Rational)
    (hp : p ∈ L.defining.defining.weight A.γ) (hq : q ∈ L.defining.defining.weight A.γ)
    (t z : ℝ) :
    ⟪A.H L.defining.defining (A.adjugate L.defining t (A.liftStep L t z p)),q⟫_ℂ =
    ⟪A.H L.defining.defining (A.adjugate L.defining t p),A.liftStep L t z q⟫_ℂ := by
  have hh := hl.defining.defining
  have hw := map_weight _ (L.crossing_equiv z t) (adjugate_weight hl.defining hp t)
  rw [liftStep,comp_apply,comp_apply,adjugate_exchange ha hl hp,
    inside_adjoint ha hl z hw hq,opposition_map hh hh _ (L.crossing_equiv z t),crossing_adjoint]

end Order
end Upq.Angular
