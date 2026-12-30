import Upq.Aq.RootGrading
import ClassicalFPP.GradedCoinductionMultiplicity

/-! # Weights and the minimum grade in normalized coinduction -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
section Bound
set_option quotPrecheck false
variable {B g ι : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (r : LieSubalgebra ℂ g) {L : GKCoordinates B g} [L.Presentation] {Q : GKCoordinates B r} [Q.Presentation]
  (Z : Representations.{0} Q) (hP : EnvelopingCoaction.PreservesBracket L.adjoint)

local notation "M" => RationalCoinduction.coinduced.{0,0,0} r Z hP
open RationalCoinduction

theorem coinduced_weight {N : Submodule ℂ g} (hc : IsCompl N r.toSubmodule)
    (b : Module.Basis ι ℂ N) (wt : ι → ℂ) (T : r)
    (hb : ∀ i, ⁅T.val,(b i).val⁆ = wt i • (b i).val)
    (s : ℂ) (hs : ∀ v, Z.action T v = s • v)
    (w : ℂ) (v : (M).V)
    (hv : (M).action T.val v = w • v) (hn : v ≠ 0) :
    ∃ a : List ι, w = s - (a.map wt).sum ∧
      (a = [] → RationalCoinduction.evaluation.{0,0,0} r Z hP v ≠ 0) := by
  let := (inferInstance : L.Presentation).pair.finite
  obtain ⟨a,ha,h⟩ := coinduced_jointEigenvalue_eq_word r Z hP hc b
    (fun _ : Unit ↦ T) (fun _ ↦ wt) (fun _ ↦ hb) (fun _ ↦ s) (fun _ ↦ hs)
    (fun _ ↦ w) v hn (fun _ ↦ hv)
  refine ⟨a,h (),?_⟩
  rintro rfl
  have h1 : envelopingAntipode (1 : UniversalEnvelopingAlgebra ℂ g) = 1 := by
    simpa only [map_one] using envelopingAntipode_algebraMap (g := g) 1
  rw [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil, h1,
    ← inducingEvaluation_eq_toEnveloping_one] at ha
  exact ha

theorem weight_sum_nonpos {d : ι → ℂ} (hd : ∀ i, (d i).re ≤ 0) (a : List ι) :
    (a.map d).sum.re ≤ 0 := by
  induction a with
  | nil => simp
  | cons i b ih => exact add_nonpos (hd i) ih

theorem coinduced_bound {N : Submodule ℂ g} (hc : IsCompl N r.toSubmodule)
    (b : Module.Basis ι ℂ N) (wt : ι → ℂ) (T : r)
    (hb : ∀ i, ⁅T.val,(b i).val⁆ = wt i • (b i).val) (hwtn : ∀ i, (wt i).re < 0)
    (s : ℂ) (hs : ∀ v, Z.action T v = s • v)
    (w : ℂ) (hw : w.re ≤ s.re) (v : (M).V)
    (hv : (M).action T.val v = w • v) (hn : v ≠ 0) :
    w = s ∧ RationalCoinduction.evaluation.{0,0,0} r Z hP v ≠ 0 := by
  obtain ⟨a,hw',ha⟩ := coinduced_weight r Z hP hc b wt T hb s hs w v hv hn
  cases a with
  | nil => exact ⟨by simpa using hw',ha rfl⟩
  | cons j a =>
    rw [hw',List.map_cons,List.sum_cons,Complex.sub_re,Complex.add_re] at hw
    linarith [weight_sum_nonpos (d := wt) (fun i ↦ (hwtn i).le) a,hwtn j]

end Bound
end Upq.Aq
