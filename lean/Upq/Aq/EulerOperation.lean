import Upq.Aq.EulerValues

/-! # The Euler class in the basis of regular Levi numerators -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor.FiniteInduction
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {α : Type}

theorem line (P : Parabolic G I) (Z : Representations.{0} P.pair) (hz : P.character Z) :
    HasEuler P Z (initial (classes G) I) := by
  obtain ⟨e,c,x,he,hr,hx,hn⟩ := line_numerator P Z hz
  rw [initial,← hr]
  exact of_character P e c x he hx Z (FiniteDimensional.of_finrank_eq_succ hz.1) hn

variable [Fintype α] [DecidableEq α] (P : Parabolic G I) (e : α ≃ Fin (p+q)) {c r : α → ℤ}

theorem well_defined (hr : chamber c r r)
    {F A B} (ha : Evaluates P e c r F A) (hb : Evaluates P e c r F B) : A = B := by
  obtain ⟨X,hX,hx,h₁⟩ := ha
  obtain ⟨Y,hY,hy,h₂⟩ := hb
  exact same rfl rfl P P e e (fun _ ↦ rfl) X Y hX hY
    (inducing_eq_of_shifted hr P e X Y (hx.trans hy.symm)) h₁ h₂

theorem expansion (he : ∀ i, ((P.layout.block (e i)).val:ℤ) = c i)
    (hr : chamber c r r) (Z : Representations.{0} P.pair) (hz : FiniteDimensional ℂ Z.V) :
    HasEuler P Z (onChamber c r
      (fun x ↦ classes G (opens 0 I) (closes 0 I) (enum fun i ↦ (c i,x i)))
      (shiftedCharacter P e c r Z)) := by
  let V (x : α → ℤ) := classes G (opens 0 I) (closes 0 I) (enum fun i ↦ (c i,x i))
  let E := onChamber c r V
  have basis (x) (hx : chamber c r x) : Evaluates P e c r (numerator c x) (E (numerator c x)) := by
    obtain ⟨Y,hY,hy,_⟩ := basis_representation P e he hr hx
    refine ⟨Y,hY,hy,?_⟩
    rw [show E (numerator c x) = V x from onChamber_numerator c hr V hx]
    refine of_character P e c x he ⟨hx.1,fun _ _ _ h ↦ h⟩ Y hY ?_
    rw [shiftedCharacter,← hr.shift hx]
    exact hy
  obtain ⟨A,hA⟩ := finite_euler P Z hz
  have key := evaluate_regular P e he hr E (well_defined P e hr) basis hz hA
  exact key ▸ hA

/-- Character evaluation in every chamber, including the given realization
at each determinant character. -/
def operation (G : UnitaryPair p q) : EulerOperation G where
  V := classes G
  line _ P Z hz := line P Z hz
  character := by
    intro I hs α _ _ c r hc hr
    obtain ⟨_,P,_⟩ := induction_exists G hs
    obtain ⟨e,he⟩ := ordered_slots P.layout c hc
    exact ⟨P,⟨e,he,expansion P e he hr⟩⟩

end Upq.Aq.Pf.WeylTensor.FiniteInduction

namespace Upq.Aq.Pf
variable {p q : ℕ}

def External.cohomologicalEuler (G : UnitaryPair p q) : WeylTensor.EulerOperation G :=
  WeylTensor.FiniteInduction.operation G

def External.eulerInduction (G : UnitaryPair p q) : LeviInduction G :=
  (External.cohomologicalEuler G).induction

def External.leviCharacters (G : UnitaryPair p q) : Family G :=
  (External.eulerInduction G).family

end Upq.Aq.Pf
end
