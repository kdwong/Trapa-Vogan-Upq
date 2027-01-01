import Upq.CartanFormula
import Upq.OscillatorMinimum
import Upq.OscillatorKernelAction
import Upq.OscillatorTranslation
import Upq.GridFactors
import Upq.GridCauchy
import Upq.HarmonicOrthogonality

/-! # The ordinary correspondence and the common convergence range -/

noncomputable section
open MeasureTheory
namespace Upq
attribute [local instance 100] LieRing.ofAssociativeRing
open Cartan Oscillator

/-- The polynomial oscillator for one dual pair. All statements concern
the same two Lie algebra actions on the same space of polynomials. -/
structure Oscillator.Realization (D : Datum) (a b : ℤ) (r s : ℕ) where
  W : Joint D r s
  L : W.Polynomial a b
  noncompact : L.Noncompact
  transfer : W.tensor.Transfer a b

namespace Oscillator.Realization
variable {D : Datum} {P : Polar D.p D.q} {S : Oscillator.Source D P}
  {a b : ℤ} {r s : ℕ} (R : Realization D a b r s)
  (hd : Differentiates D S.matrix D.X.action) (h : (r:ℤ)-s = a-b)

include h in
theorem identities : R.L.Infinitesimal := R.L.infinitesimal R.noncompact h

abbrev F := R.L.stage h (R.identities h) hd
abbrev A := R.L.actions h (R.identities h) hd
abbrev C := R.L.coordinates h (R.identities h) hd

theorem generation : (R.A hd h).Generated := R.L.generated h (R.identities h) hd R.noncompact

theorem source_generation : (R.A hd h).GeneratesSource a b :=
  R.L.generatesSource h (R.identities h) hd R.noncompact

theorem bargmann : (R.C hd h).Bargmann := R.L.bargmann h (R.identities h) hd

theorem harishChandra (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s)
    (hc : ((R.F hd h).fock a b).SchurDecomposition) : R.W.tensor.lift.IsHarishChandra := by
  apply R.W.tensor.lift.isHarishChandra_iff.mpr
  exact ⟨(R.A hd h).finite_generation (R.source_generation hd h) R.L.finite_grade,
    (R.A hd h).admissible hr hs (R.generation hd h) (R.C hd h).fits hc⟩

end Oscillator.Realization

/-- Independent classical inputs for ordinary theta lifting. -/
axiom External.polynomialOscillator (D : Datum) (a b : ℤ) (_ : 0 < D.p) (_ : 0 < D.q) :
    (polarMeasure D.p D.q).IsHaarMeasure ∧ Nonempty (Globalization D) ∧
      ∀ r s : ℕ, D.p+D.q ≤ r → D.p+D.q ≤ s → (r : ℤ)-s = a-b →
        Nonempty (Oscillator.Realization D a b r s)

/-- The same Cartan measure and one threshold suffice for all ranks. -/
theorem External.ordinaryFock (D : Datum) (a b : ℤ) (hp : 0 < D.p) (hq : 0 < D.q) :
    ∃ μ : Measure (Cartan (min D.p D.q)), IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
    ∃ N : ℕ, ∃ M : ∀ r s : ℕ, D.p+D.q ≤ r → D.p+D.q ≤ s →
        (r : ℤ) - s = a - b → Fock D a b r s,
      ∀ r s hr hs hd, let F := M r s hr hs hd
      F.SchurDecomposition ∧ F.SeeSaw ∧ F.Duality ∧ (N ≤ r+s → F.TensorPairing μ) ∧
        ∃ j : F.P.Inclusion (M (r+1) (s+1) (by omega) (by omega) (by omega)).P
           (Columns.standard hr hs),
          F.AddedColumns (M (r+1) (s+1) (by omega) (by omega) (by omega)) j := by
  obtain ⟨hP,⟨X⟩,h⟩ := External.polynomialOscillator D a b hp hq
  let P := ofPolarMeasure hP
  have hx := X.derivative P
  obtain ⟨N,hN⟩ := exists_nat_gt ((X.source P).exponent + 2*((D.p:ℝ)+D.q-1))
  let R (r s) hr hs hd := Classical.choice (h r s hr hs hd)
  refine ⟨Polar.cartanMeasure D.p D.q,inferInstance,inferInstance,N,
    fun r s hr hs hd ↦ ((R r s hr hs hd).F hx hd).fock a b,?_⟩
  intro r s hr hs hd
  let U := R r s hr hs hd
  have hd' : ((r+1 : ℕ) : ℤ)-(s+1 : ℕ) = a-b := by omega
  let W := R (r+1) (s+1) (by omega) (by omega) hd'
  have hU := (U.bargmann hx hd).factors hd
  have hW := (W.bargmann hx hd').factors hd'
  let A := U.A hx hd
  let C := U.C hx hd
  have ha := A.unitary hU.positive
  have hc := C.cauchy hr hs hd
  have hsch := A.schur ha hc
  have hg := U.generation hx hd
  refine ⟨hsch,A.seeSaw hr hs (U.harishChandra hx hd hr hs hsch) hg C.fits a b,
    A.duality hr hs hc (C.lower hd) C.fits ha hg (U.source_generation hx hd) U.transfer,?_,?_⟩
  · intro hn
    apply (U.F hx hd).tensorPairing (hU.bounded hd) _ a b
    exact hN.trans_le (by exact_mod_cast hn)
  · let e := Stage.Coordinates.extension hU hW (Columns.standard hr hs) hd
    obtain ⟨T⟩ := e.lift ha ((W.A hx hd').unitary hW.positive)
    exact ⟨T.inclusion,T.added a b⟩

end Upq
