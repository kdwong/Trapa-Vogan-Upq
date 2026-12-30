import Upq.Oscillator

/-! # A family of dual pairs obtained by adjoining pairs of columns -/

noncomputable section
open ClassicalFPP MeasureTheory
namespace Upq
open PolynomialSpace

structure ThetaFamily (D : Datum) (a b : ℤ) where
  r : ℕ
  s : ℕ
  hr : D.p + D.q ≤ r
  hs : D.p + D.q ≤ s
  balance : (r : ℤ) - s = a - b
  measure : Measure (Cartan (min D.p D.q))
  [finite : IsFiniteMeasure measure]
  [support : measure.IsOpenPosMeasure]
  fibre : ∀ n : ℕ, Fock D a b (r+n) (s+n)
  cauchy : ∀ n, (fibre n).Cauchy
  stable : ∀ n, (fibre n).StableRange
  duality : ∀ n, (fibre n).Duality
  pairing : ∀ n, (fibre n).Pairing measure
  includeColumn : ∀ n, (fibre n).P.Inclusion (fibre (n+1)).P
    (Columns.standard (hr.trans (Nat.le_add_right r n)) (hs.trans (Nat.le_add_right s n)))
  tensor : ∀ n, (fibre n).TensorRule (F' := fibre (n+1)) (includeColumn n)

attribute [instance] ThetaFamily.finite ThetaFamily.support

namespace ThetaFamily
variable {D : Datum} {a b : ℤ} (U : ThetaFamily D a b) (Q : Shape D.p D.q)

def cauchyEquiv (n : ℕ) : D.Source a b Q ≃ₗ⋆[ℂ] Harmonic (U.fibre n).P Q :=
  Classical.choose (U.cauchy n Q)

/-- At the first rank use the compact Cauchy decomposition. At every
subsequent rank use only the inclusion by constants. -/
def transported : ∀ n : ℕ, D.Source a b Q ≃ₗ⋆[ℂ] Harmonic (U.fibre n).P Q
  | 0 => U.cauchyEquiv Q 0
  | n+1 => PolynomialSpace.extend (U.includeColumn n) Q (transported n) (U.cauchyEquiv Q (n+1))

def representative (n : ℕ) : D.Source a b Q →ₗ⋆[ℂ] (U.fibre n).P.V :=
  (Harmonic (U.fibre n).P Q).subtype.comp (U.transported Q n).toLinearMap

theorem representative_succ (n : ℕ) (v : D.Source a b Q) :
    U.representative Q (n+1) v = (U.includeColumn n).map (U.representative Q n v) := by
  change (U.transported Q (n+1) v).val = _
  rw [transported, extend_apply]
  rfl

def stage (n : ℕ) : ThetaStage D a b (U.r+n) (U.s+n) where
  G := (U.fibre n).G
  T := (U.fibre n).T
  vector Q := (U.fibre n).π.comp (U.representative Q n)

theorem spectrum (n : ℕ) : (U.stage n).Spectrum := by
  refine ⟨(U.stable n).hc, (U.stable n).support, ?_⟩
  intro Q
  change LinearMap.range ((U.fibre n).π.comp (U.representative Q n)) =
    (U.fibre n).G.hw (U.fibre n).T (Q.target _ _)
  rw [← (U.stable n).harmonics Q]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(U.transported Q n x).property,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx⟩ := (U.transported Q n).surjective ⟨y,hy⟩
    exact ⟨x,congrArg (U.fibre n).π (congrArg Subtype.val hx)⟩

theorem correspondence (n : ℕ) : (U.stage n).Correspondence :=
  ⟨(U.duality n).minimal, (U.duality n).character⟩

end ThetaFamily
end Upq
