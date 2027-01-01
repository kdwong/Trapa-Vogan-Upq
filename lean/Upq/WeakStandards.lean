import Upq.RealCoroots
import Upq.InducedSums
import Upq.Aq.PositiveSystems
import Upq.Aq.PrincipalReindex
import Upq.Aq.FibreCharacter

/-! # Real parabolic induction and the rank-one character identity -/

noncomputable section
open ClassicalFPP CategoryTheory Equiv
open scoped Classical
namespace Upq
open Aq.Pf.Isotropic Angular
variable {p q r : ℕ} {G : UnitaryPair p q}

/-- There are p-r positive and q-r negative coordinates left over
after removing the r isotropic pairs. -/
abbrev remaining (p q r : ℕ) := (p-r) + (q-r)

/-- At split rank r the residual inducing module is a nonzero limit
of discrete series for U(p-r,q-r). The split differential is 2ν.
The one-coordinate unitary induction takes place in U(p-r,q-r)
when its inducing module has residual group U(p-r-1,q-r-1). -/
structure WeakStandards (G : UnitaryPair p q) where
  factor : ∀ r, UnitaryPair (p-r) (q-r)
  limits : ∀ {r}, (factor r).HC → Prop
  induce : ∀ {r}, Weight r → (Fin r → ℝ) → ((factor r).HC ⥤ Representations.{0} G.pair)
  additive : ∀ {r} (γ : Weight r) ν, (induce γ ν).Additive
  hc : ∀ {r} {X : (factor r).HC}, limits X → ∀ (γ : Weight r) ν,
    ((induce γ ν).obj X).IsHarishChandra
  leading : q ≤ p → ∃ X : (factor q).HC, limits X ∧
    ∀ (γ : Weight q) (ν : Fin q → ℝ), Chamber.TypeL γ ν (p-q) 1 →
      ∃ a : Axes p q, Nonempty (Induced a 1
        (Fibre.differential 1 (fun i ↦ complexCharacter (γ i,ν i)) (Space.unitType (p-q)))
        ((induce γ ν).obj X))
  restriction : ∀ {r} {X : (factor r).HC}, limits X → ∀ (γ : Weight r) ν μ,
    G.multiplicity ((induce γ ν).obj X) μ = G.multiplicity ((induce γ 0).obj X) μ
  ordinary : ∀ {r} {X : (factor r).HC}, limits X → ∀ (γ : Weight r) ν,
    RealCoroot.Regular γ ν (remaining p q r) →
    ∃ J : G.SimpleQuotient ((induce γ ν).obj X),
      (∀ Q : G.SimpleQuotient ((induce γ ν).obj X), Nonempty (Q.Y ≅ J.Y)) ∧
      ∀ μ, G.Lowest ((induce γ ν).obj X) μ → G.Occurs J.Y μ
  inner : ∀ {r}, ℤ → (factor (r+1)).HC → (factor r).HC
  stages : ∀ {r} {X : (factor (r+1)).HC}, limits X →
    ∀ (γ : Weight (r+1)) (ν : Fin (r+1) → ℝ) i, ν i = 0 →
      Nonempty ((induce γ ν).obj X ≅
        (induce (γ ∘ i.succAbove) (ν ∘ i.succAbove)).obj (inner (γ i) X))
  rankOne : ∀ {r} {X : (factor (r+1)).HC}, limits X → ∀ m : ℤ,
    (∀ u : RealCoroot.Order 1 (remaining p q (r+1)), RealCoroot.value m u 0 = -1) →
    ∃ (n : ℕ) (_ : n = 1 ∨ n = 2) (Y : Fin n → (factor r).HC),
      (∀ j, limits (Y j)) ∧ Decomposition (inner m X) Y

/-- Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1, (6.4), p. 34,
Proposition 6.6(2), Theorem 9.2 and (9.3e). -/
axiom External.weakStandards (G : UnitaryPair p q) : Nonempty (WeakStandards G)

namespace WeakStandards
variable (S : WeakStandards G)

theorem minimal (hp : q ≤ p) :
    ∃ X : (S.factor q).HC, S.limits X ∧
      ∀ (γ : Weight q) (ν : Fin q → ℝ) (σ : Perm (Fin q)), (∀ i, 0 ≤ ν i) →
        Antitone (ν ∘ σ) →
        Principal G ((S.induce (γ ∘ σ) (ν ∘ σ)).obj X) γ ν σ := by
  obtain ⟨X,hX,h⟩ := S.leading hp
  refine ⟨X,hX,fun γ ν σ hν ha ↦ ?_⟩
  obtain ⟨a,⟨H⟩⟩ := h (γ ∘ σ) (ν ∘ σ)
    (Chamber.typeL _ _ _ (fun i ↦ hν (σ i)) ha)
  rw [Fibre.differential_principal] at H
  have e := H.reindex (γ' := γ) (ν' := 2 • ν) a σ (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [mul_one] at e
  exact ⟨a,e⟩

end WeakStandards
end Upq
end
