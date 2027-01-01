import Upq.CartanPoint
import Upq.CartanSymmetry

/-! # Polar integration from the full Cartan formula -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

open MeasureTheory

abbrev Coordinates (p q : ℕ) := Cartan (min p q) × (↥(rotations p q) × ↥(rotations p q))

def polarProduct (p q : ℕ) : Measure (Coordinates p q) :=
  (radial (min p q) (excess p q)).prod ((probability p q).prod (probability p q))

def decompose (z : Coordinates p q) : RealGroup p q :=
  z.2.1.val * cartanPoint p q z.1 * z.2.2.val

theorem measurable_decompose : Measurable (decompose (p := p) (q := q)) := by
  apply Continuous.measurable
  exact ((continuous_subtype_val.comp continuous_snd.fst).mul
    ((continuous_cartan p q).comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd.snd)

/-- The image of the Cartan density and the two normalized compact measures. -/
def polarMeasure (p q : ℕ) : Measure (RealGroup p q) := (polarProduct p q).map decompose

instance polar_inverse (p q : ℕ) : (polarMeasure p q).IsInvInvariant := by
  let τ := fun z : Coordinates p q ↦ (-z.1,(z.2.2⁻¹,z.2.1⁻¹))
  have hτ : MeasurePreserving τ (polarProduct p q) (polarProduct p q) :=
    (preserve_radial _ _).prod (preserve_angles p q)
  have he : Inv.inv ∘ decompose = (decompose (p := p) (q := q)) ∘ τ := by
    funext z
    simp only [Function.comp_apply,decompose,τ,_root_.mul_inv_rev,cartan_inv,mul_assoc]
    rfl
  constructor
  rw [Measure.inv_def,polarMeasure,Measure.map_map measurable_inv measurable_decompose,he,
    ← Measure.map_map measurable_decompose hτ.measurable,hτ.map_eq]

/-- Left Haar measure in Cartan coordinates suffices. Both inversion
and all right translations then preserve the resulting measure. -/
def ofPolarMeasure (h : (polarMeasure p q).IsHaarMeasure) : Polar p q where
  a := cartanPoint p q
  entry := cartan_entries p q
  continuous := continuous_cartan p q
  haar := polarMeasure p q
  left := h
  right := by
    rw [← Measure.inv_eq_self (polarMeasure p q)]
    infer_instance
  inverse := inferInstance
  angular := probability p q
  prob := probability_one p q
  formula := ⟨measurable_decompose,rfl⟩

end Upq.Cartan
end
