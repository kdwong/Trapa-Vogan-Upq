import Upq.Aq.OpenChamber

/-! # Principal series for all orders and all real parameters -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

namespace InitialLines

theorem realize (S : WeakStandards G) (hp : q ≤ p) (γ : Weight q)
    (ν : Fin q → ℝ) (σ : Perm (Fin q)) : Realizable G σ γ ν := by
  obtain ⟨u,hu,hν,hσ⟩ := lift (G := G) σ ν
  obtain ⟨X,hX,h⟩ := S.minimal hp
  exact hu γ ν ⟨_,S.hc hX _ _,h (angular γ u) _ σ hν hσ.antitone⟩

end InitialLines
end Upq.Aq.Pf.Isotropic
end
