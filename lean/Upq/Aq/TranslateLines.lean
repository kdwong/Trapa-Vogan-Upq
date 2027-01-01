import Upq.Aq.TranslateInduction
import Upq.WeakStandards

/-! # Translation of the inducing characters of an initial segment -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

namespace InitialLines
variable {γ : Weight q} {ν : Fin q → ℝ}

def step (σ : Perm (Fin q)) (k : ℕ) (i : Fin q) : ℕ :=
  if (σ.symm i).val < k then 1 else 0

def angular (γ : Weight q) (z : Fin q → ℕ) : Weight q := fun i ↦ γ i + z i
def radial (ν : Fin q → ℝ) (z : Fin q → ℕ) : Fin q → ℝ := fun i ↦ ν i + (z i : ℝ)/2

theorem step_eigenvalue {k : ℕ} (hk : k ≤ q) (i : Pos q) :
    Fibre.eigenvalue h σ (angular γ (step σ k)) (2 • radial ν (step σ k)) i =
      Fibre.eigenvalue h σ γ (2 • ν) i +
        if level σ (.inl i : AllSlots q h) < k then 1 else 0 := by
  cases i with
  | inl i =>
    by_cases hi : (σ.symm i).val < k <;>
      simp [Fibre.eigenvalue,level,angular,radial,step,hi,two_smul]
    ring
  | inr i =>
    have he : ¬ 2*(q:ℤ) - (σ.symm i).val < k := by omega
    simp [Fibre.eigenvalue,level,angular,radial,two_smul,he]

theorem step_action {k : ℕ} (hk : k ≤ q) (L : Space h) (i j : AllSlots q h) (v : L.V) :
    Fibre.principal σ (angular γ (step σ k)) (2 • radial ν (step σ k)) L i j v =
      Fibre.principal σ γ (2 • ν) L i j v + weight σ k i j • v := by
  rcases i with (i|i) <;> rcases j with (j|j)
  · by_cases e : i = j
    · subst j
      simp only [Fibre.principal,if_true,step_eigenvalue hk]
      by_cases hs : level σ (.inl i : AllSlots q h) < k <;>
        simp [hs,weight,add_smul]
    simp [Fibre.principal,e,weight]
  · simp [Fibre.principal,weight]
  · simp [Fibre.principal,weight]
  simp [Fibre.principal,weight,level,not_lt.mpr hk]

def Realizable (G : UnitaryPair p q) (σ : Perm (Fin q)) (γ : Weight q) (ν : Fin q → ℝ) : Prop :=
  ∃ M : Representations.{0} G.pair, M.IsHarishChandra ∧ Principal G M γ ν σ

theorem descend {k : ℕ} (hk : k ≤ q)
    (H : Realizable G σ (angular γ (step σ k)) (radial ν (step σ k))) : Realizable G σ γ ν := by
  obtain ⟨M,hM,a,⟨H⟩⟩ := H
  obtain ⟨N,hn,h⟩ := translate hM H (step_action hk (Space.unitType (p-q)))
  exact ⟨N,hn,a,h⟩

end InitialLines
end Upq.Aq.Pf.Isotropic
end
