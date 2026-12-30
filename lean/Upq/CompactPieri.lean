import Upq.CompactHighest
import Upq.DefiningRational

/-! # Ordinary Pieri decomposition for a single compact factor

The input is the classical one-box rule, with multiplicities of distinct
highest weights. See Macdonald, Symmetric Functions and Hall Polynomials,
Chapter I, §5. Determinant twists allow arbitrary integral weights. -/

noncomputable section
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ}

def AddBox (γ δ : Weight n) := Antitone δ ∧ ∃ j, δ = γ + box j

namespace Space

/-- Orthogonal decomposition, with a chosen isometric inclusion of each type. -/
structure Decomposition (M : Space n) where
  r : ℕ
  L : Fin r → Space n
  δ : Fin r → Weight n
  simple : ∀ i, (L i).Simple (δ i)
  emb : ∀ i, Embedding (L i) M
  orth : ∀ i j, i ≠ j → ∀ x y, ⟪(emb i).f x,(emb j).f y⟫_ℂ = 0
  complete : ∀ x : M.V, ∃ v : ∀ i, (L i).V, x = ∑ i, (emb i).f (v i)

def Decomposition.Types {M : Space n} (D : M.Decomposition) (P : Weight n → Prop) :=
  (∀ i, P (D.δ i)) ∧ ∀ δ, P δ → ∃ i, D.δ i = δ

/-- The two compact Pieri rules, with the unitary structure obtained
by taking orthogonal complements. -/
axiom External.pieri {L : Space n} {δ : Weight n} (hl : L.Simple δ) :
    (∃ D : L.defining.Decomposition, D.Types (AddBox δ)) ∧
    ∃ D : L.contragredient.Decomposition, D.Types (Subtract δ)

/-- Every weight of a simple module is dominated by its highest weight.
Here the partial sum includes the index k. -/
axiom External.dominance {L : Space n} {δ : Weight n} (hl : L.Simple δ)
    {γ : Weight n} {v : L.V} (hv : v ∈ L.weight γ) (hn : v ≠ 0) (k : Fin n) :
    ∑ i ∈ Finset.Iic k, γ i ≤ ∑ i ∈ Finset.Iic k, δ i

end Space
end Upq.Angular
