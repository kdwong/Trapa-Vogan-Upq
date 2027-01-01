import Upq.TraceTranslation

/-! # The two determinant twists in Przebinda's correspondence -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule


def sourceTwist (a b : ℤ) : ℝ := ((a : ℝ)+b)/2
def targetTwist (p q : ℕ) : ℝ := ((q : ℝ)-p)/2

theorem shifted_inverse {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (c : ℝ) : shifted (shifted σ (-c)) c = σ := by
  ext x v
  simp [shifted, characterTwistAt_apply]

private theorem list_extend {n m : ℕ} (h : n ≤ m) (Λ : Fin n → ℝ) (t u : ℝ) :
    (List.ofFn fun i : Fin m ↦
      (if hi : i.val < n then Λ ⟨i.val,hi⟩ - t
       else (((m-n : ℕ) : ℝ) - 1 - 2 * ((i.val - n : ℕ) : ℝ))/2) + u) =
      ((List.ofFn (fun i ↦ Λ i - t)) ++ List.ofFn (rho (m-n))).map (· + u) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.ofFn_add, List.map_append, List.map_ofFn, List.map_ofFn, Nat.add_sub_cancel_left]
  congr 1
  · apply congrArg List.ofFn
    funext i
    simp
  · apply congrArg List.ofFn
    funext i
    simp [rho]

/-- Przebinda's theorem in ordinary oscillator coordinates. No choice
of a representative of the target Weyl orbit is prescribed. -/
def Joint.Transfer (J : Joint D r s) (a b : ℤ) : Prop :=
  ∀ (Y : J.G.SimpleQuotient J.lift) (Λ : Fin (D.p+D.q) → ℝ),
    Central (shifted (D.G.coords.matrixAction D.X) (-sourceTwist a b)) Λ →
    ∃ ν : Fin (r+s) → ℝ,
      Central (shifted (J.G.coords.matrixAction Y.Y) (-targetTwist D.p D.q)) ν ∧
      (List.ofFn ν).Perm (List.ofFn Λ ++ List.ofFn (rho (r+s-(D.p+D.q))))

namespace Stage
variable (F : Stage S r s)

theorem character (hr : D.p+D.q ≤ r) (hc : F.J.Transfer a b)
    (Y : F.J.G.SimpleQuotient F.J.lift) (Λ : Fin (D.p+D.q) → ℝ)
    (h : D.G.coords.HasMatrixInfinitesimalCharacter D.X Λ) :
    F.J.G.coords.HasMatrixInfinitesimalCharacter Y.Y (thetaParameter D.p D.q r s a b Λ) := by
  have hX : Central (D.G.coords.matrixAction D.X) Λ := h
  obtain ⟨ν,hν,hp⟩ := hc Y _ (hX.shift (-sourceTwist a b))
  have hy := hν.shift (targetTwist D.p D.q)
  rw [shifted_inverse] at hy
  let := Y.simple.1
  apply (F.J.G.coords.character_iff_permutation Y.Y (fun i ↦ ν i + targetTwist D.p D.q) _ hy).mpr
  rw [show List.ofFn (thetaParameter D.p D.q r s a b Λ) = _ from
    list_extend (hr.trans (Nat.le_add_right r s)) Λ (sourceTwist a b) (targetTwist D.p D.q),
    List.ofFn_comp' ν (· + targetTwist D.p D.q)]
  simpa only [sub_eq_add_neg] using hp.symm.map (· + targetTwist D.p D.q)

end Stage
end Upq.Oscillator
end
