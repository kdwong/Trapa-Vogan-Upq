import Upq.CharacterDerivative
import Upq.Aq.PrincipalAction

/-! # The normalized inducing module of a family of complex characters -/

noncomputable section
open ClassicalFPP Equiv
namespace Upq.Aq.Pf.Isotropic.Fibre
open Angular
variable {n h : ℕ} (σ : Perm (Fin n)) (χ : Fin n → ℂˣ →ₜ* ℂ) (L : Space h)

/-- The generators of the two isotropic lines act through the sum
and the difference of the compact and split differentials, divided by
two. Normalization adds one half of the nilradical trace. -/
def diagonalWeight (h : ℕ) (i : Pos n) : ℂ :=
  Sum.elim (fun k ↦ (compactDerivative (χ k) + splitDerivative (χ k))/2)
    (fun k ↦ (compactDerivative (χ k) - splitDerivative (χ k))/2) i +
    Axial.halfModulus (h := h) σ (.inl i)

def differential : Units n h L.V
  | .inl i, .inl j => if i = j then diagonalWeight σ χ h i • LinearMap.id else 0
  | .inr i, .inr j => L.E i j
  | _, _ => 0

theorem complex_characters (c : Fin n → Character) :
    differential σ (fun i ↦ complexCharacter (c i)) L =
      principal σ (fun i ↦ (c i).1) (fun i ↦ 2*(c i).2) L := by
  funext i j
  rcases i with (i|i) <;> rcases j with (j|j) <;> try rfl
  have hw (i : Pos n) : diagonalWeight σ (fun i ↦ complexCharacter (c i)) h i =
      (eigenvalue h σ (fun i ↦ (c i).1) (fun i ↦ 2*(c i).2) i : ℂ) := by
    cases i <;> simp [diagonalWeight,compact_value,split_value,eigenvalue]
  simp only [differential,principal,hw]

theorem differential_principal (γ : Weight n) (ν : Fin n → ℝ) :
    differential σ (fun i ↦ complexCharacter (γ i,ν i)) L =
      principal σ γ (2 • ν) L := by
  rw [complex_characters]
  refine congrArg (fun t ↦ principal σ γ t L) (show (fun i ↦ 2*ν i) = 2 • ν from ?_)
  funext i
  simp [two_smul,two_mul]

end Upq.Aq.Pf.Isotropic.Fibre
end
