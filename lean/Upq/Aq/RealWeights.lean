import Upq.Aq.PrincipalTensor
import Upq.Aq.LeviNumerator

/-! # Diagonal characters of the real inducing parabolic -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

/-- The two weights on each isotropic line are separate one-dimensional
factors. Only the residual compact coordinates can be permuted. -/
def blocks {q h : ℕ} : AllSlots q h → Option (Fin q ⊕ Fin q) :=
  Sum.elim some (fun _ ↦ none)

abbrev pos (i : Fin q) : AllSlots q h := .inl (.inl i)
abbrev neg (i : Fin q) : AllSlots q h := .inl (.inr i)
abbrev rest (i : Fin h) : AllSlots q h := .inr i

/-- The ordered isotropic lines, the residual space, and the opposite
lines in reverse order. The residual space occupies a single level. -/
def level (σ : Perm (Fin q)) : AllSlots q h → ℤ
  | .inl (.inl i) => (σ.symm i).val
  | .inl (.inr i) => 2*(q:ℤ) - (σ.symm i).val
  | .inr _ => q

/-- The shift from the eigenvalues in the evaluation fibre to the
restored coordinates of the infinitesimal character. -/
def offset (p : ℕ) (σ : Perm (Fin q)) : AllSlots q h → ℤ
  | .inl (.inl i) => (σ.symm i).val
  | .inl (.inr i) => (p:ℤ)+q-1-(σ.symm i).val
  | .inr j => (p:ℤ)-1-j.val

def raw (p : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) := x - offset p σ

theorem angular_raw (p : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) (i : Fin q) :
    raw p σ x (pos i) + raw p σ x (neg i) = angular p x i := by
  simp only [raw,Pi.sub_apply,pos,neg,offset,angular]
  ring

theorem regular (σ : Perm (Fin q)) (hx : Antitone (remaining p x)) :
    chamber blocks (offset p σ) x := by
  have lt (i j : Fin h) (hi : i < j) : x (rest j) < x (rest i) := by
    have := hx hi.le
    unfold remaining at this
    unfold rest
    omega
  constructor
  · rintro (i|i) (j|j) he <;> simp [blocks] at he
    · exact congrArg Sum.inl he.1
    · rcases lt_trichotomy i j with h|rfl|h
      · exact False.elim ((lt i j h).ne he.symm)
      · rfl
      · exact False.elim ((lt j i h).ne he)
  rintro (i|i) (j|j) he hj <;> simp [blocks] at he
  · exact False.elim (hj.ne (by rw [he]))
  · apply lt j i
    simp only [offset] at hj
    omega

theorem offset_regular (p : ℕ) (σ : Perm (Fin q)) :
    chamber (blocks (h := h)) (offset p σ) (offset p σ) := by
  apply regular (p := p)
  intro i j _
  simp [remaining,offset]

def evalInd (p : ℕ) (σ : Perm (Fin q)) (I : (AllSlots q h → ℤ) → Virtual G) :=
  onChamber blocks (offset p σ) I

theorem eval_numerator (σ : Perm (Fin q)) (I : (AllSlots q h → ℤ) → Virtual G)
    (hx : Antitone (remaining p x)) : evalInd p σ I (numerator blocks x) = I x :=
  onChamber_numerator blocks (offset_regular p σ) _ (regular σ hx)

end Upq.Aq.Pf.Isotropic
end
