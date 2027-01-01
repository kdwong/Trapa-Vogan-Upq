import Upq.Aq.PrincipalLine

/-! # Parabolics of type L for a real principal series -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}


namespace Chamber
variable (γ : Weight q) (ν : Fin q → ℝ)

/-- The Cartan involution exchanges the two lines of each isotropic pair. -/
def theta : AllSlots q h → AllSlots q h
  | .inl (.inl i) => neg i
  | .inl (.inr i) => pos i
  | .inr i => rest i

/-- The unshifted differential. The unpaired compact representation is
trivial, with infinitesimal character rho. -/
def coordinate : AllSlots q h → ℝ
  | .inl (.inl i) => (γ i:ℝ)/2 + ν i
  | .inl (.inr i) => (γ i:ℝ)/2 - ν i
  | .inr i => rho h i

/-- Equation (9.1d) of Adams–van Leeuwen–Trapa–Vogan. -/
def TypeL (h : ℕ) (σ : Perm (Fin q)) : Prop :=
  ∀ i j : AllSlots q h, ∀ m : ℤ, 0 < m →
    coordinate γ ν i - coordinate γ ν j = (m:ℝ) →
    coordinate γ ν (theta i) ≤ coordinate γ ν (theta j) →
    level σ i < level σ j

def splitPart : AllSlots q h → ℝ
  | .inl (.inl i) => ν i
  | .inl (.inr i) => -ν i
  | .inr _ => 0

theorem difference (i : AllSlots q h) :
    coordinate γ ν i - coordinate γ ν (theta i) = 2 * splitPart ν i := by
  rcases i with (i|i)|i <;> simp only [coordinate,theta,splitPart] <;> ring

theorem ordered (hv : ∀ i, 0 ≤ ν i) (hs : Antitone (ν ∘ σ)) {i j : AllSlots q h}
    (hij : level σ i ≤ level σ j) : splitPart ν j ≤ splitPart ν i := by
  have h (r t : Fin q) (e : (σ.symm r).val ≤ (σ.symm t).val) : ν t ≤ ν r := by
    simpa only [Function.comp_apply,apply_symm_apply] using hs (show σ.symm r ≤ σ.symm t from e)
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp only [level] at hij <;> simp only [splitPart]
  all_goals try omega
  · exact h i j (by omega)
  · exact (neg_nonpos.mpr (hv j)).trans (hv i)
  · exact hv i
  · exact neg_le_neg (h j i (by omega))
  · exact neg_nonpos.mpr (hv j)
  exact le_rfl

/-- Equal split exponents impose no order on the corresponding lines.
The proof includes zero exponents and the unpaired axes. -/
theorem typeL (h : ℕ) (hv : ∀ i, 0 ≤ ν i) (hs : Antitone (ν ∘ σ)) :
    TypeL γ ν h σ := by
  intro i j m hm he hu
  by_contra! hn
  have hi := ordered ν hv hs hn
  have hm' : (0:ℝ) < m := Int.cast_pos.mpr hm
  linarith [difference γ ν i,difference γ ν j]

end Chamber

end Upq.Aq.Pf.Isotropic

end
