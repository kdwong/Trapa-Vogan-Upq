import Upq.SourceSigns
import Upq.DescendedForm
import Upq.LiftCharacter

/-! # The algebraic data of the full theta lift in stable range

No sign condition is imposed on the lift. We use the compact spectrum
of the full lift, Howe's theorem on types of minimal degree in a simple
quotient, and Przebinda's transfer of infinitesimal characters. -/

noncomputable section
open ClassicalFPP
namespace Upq
variable {p q r s : ℕ}

/-- The ordinary correspondence appends ρ for GL(r+s−p−q). First
undo the twist (a+b)/2 on the source. On the target add (q−p)/2. -/
def thetaParameter (p q r s : ℕ) (a b : ℤ) (Λ : Fin (p+q) → ℝ)
    (i : Fin (r+s)) : ℝ :=
  (if h : i.val < p+q then Λ ⟨i.val,h⟩ - ((a : ℝ)+b)/2
    else (((r+s-(p+q) : ℕ) : ℝ) - 1 - 2 * ((i.val - (p+q) : ℕ) : ℝ))/2)
  + ((q : ℝ)-p)/2

theorem thetaParameter_eq {a b : ℤ} (hr : p+q ≤ r) (hd : (r : ℤ)-s = a-b)
    (Λ : Fin (p+q) → ℝ) :
    thetaParameter p q r s a b Λ = liftCharacter (r+s) q (a+s) Λ := by
  have he : (r : ℝ) - s = a - (b : ℝ) := by exact_mod_cast hd
  funext i
  unfold thetaParameter liftCharacter
  split_ifs with h
  · push_cast
    linarith
  · rw [Nat.cast_sub (hr.trans (Nat.le_add_right r s) : p+q ≤ r+s), Nat.cast_sub (by omega : p+q ≤ i.val)]
    unfold rho
    push_cast
    ring

/-- Coordinates on the harmonic multiplicity spaces map conjugate-linearly
to the full theta module. -/
structure ThetaStage (D : Datum) (a b : ℤ) (r s : ℕ) where
  G : UnitaryPair r s
  T : Representations.{0} G.pair
  vector : ∀ Q : Shape D.p D.q, D.Source a b Q →ₗ⋆[ℂ] T.V

namespace ThetaStage
variable {D : Datum} {a b : ℤ} (L : ThetaStage D a b r s)

/-- The K′-spectrum assertion for the full lift in stable range.
The image statement is the evaluation on lowest degree polynomials
in the see-saw description of Loke–Ma, Proposition 2.1, (7)–(9). -/
structure Spectrum : Prop where
  hc : L.T.IsHarishChandra
  cover : ∀ η, L.G.Occurs L.T η → ∃ Q : Shape D.p D.q, η = Q.target r s
  image : ∀ Q, LinearMap.range (L.vector Q) = L.G.hw L.T (Q.target r s)

/-- Correspondence on simple quotients, with determinant twists removed
in the source and restored in the target. These properties concern all
minimal-degree types and all infinitesimal characters, independently of S. -/
structure Correspondence : Prop where
  howe : ∀ (Y : L.G.SimpleQuotient L.T) (μ : D.Weight), D.G.Occurs D.X μ →
    (∀ ν : D.Weight, D.G.Occurs D.X ν → degree a b μ.val ≤ degree a b ν.val) →
    L.G.Occurs Y.Y (liftType r s a b μ)
  przebinda : ∀ (Y : L.G.SimpleQuotient L.T) (Λ : Fin (D.p+D.q) → ℝ),
    D.G.coords.HasMatrixInfinitesimalCharacter D.X Λ →
    L.G.coords.HasMatrixInfinitesimalCharacter Y.Y (thetaParameter D.p D.q r s a b Λ)

theorem integral (h : L.Correspondence) (hr : D.p+D.q ≤ r)
    (hd : (r : ℤ)-s = a-b) (Y : L.G.SimpleQuotient L.T) :
    L.G.IntegralCharacter Y.Y := by
  obtain ⟨Λ,hΛ,hi⟩ := D.integral
  refine ⟨_,h.przebinda Y Λ hΛ,?_⟩
  rw [thetaParameter_eq hr hd]
  exact liftCharacter_integral _ _ _ hi

end ThetaStage
end Upq
