import ClassicalFPP.ProductMultiplicityPair
import Mathlib.Algebra.Lie.Prod

noncomputable section

open WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem commute_jointActionAlgebras
    {G H g h M : Type*} [Group G] [Group H] [LieRing g] [LieAlgebra ℂ g]
    [LieRing h] [LieAlgebra ℂ h] [AddCommGroup M] [Module ℂ M]
    (ρ₁ : Representation ℂ G M) (ρ₂ : Representation ℂ H M)
    (δ₁ : g →ₗ⁅ℂ⁆ Module.End ℂ M) (δ₂ : h →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hKK : ∀ k l, Commute (ρ₁ k) (ρ₂ l))
    (hKL : ∀ k Y, Commute (ρ₁ k) (δ₂ Y))
    (hLK : ∀ Z l, Commute (δ₁ Z) (ρ₂ l))
    (hLL : ∀ Z Y, Commute (δ₁ Z) (δ₂ Y)) :
    SMulCommClass (jointActionAlgebra ρ₁ δ₁) (jointActionAlgebra ρ₂ δ₂) M := by
  constructor
  intro a b m
  have hc : Commute a.val b.val := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute b.property
    intro y hy
    apply Commute.symm
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.property
    intro x hx
    rcases hx with ⟨k, rfl⟩ | ⟨Z, rfl⟩ <;>
      rcases hy with ⟨l, rfl⟩ | ⟨Y, rfl⟩
    · exact (hKK k l).symm
    · exact (hKL k Y).symm
    · exact (hLK Z l).symm
    · exact (hLL Z Y).symm
  exact LinearMap.congr_fun hc.eq m

variable {C g h G H : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [Group G] [Group H]
  {P : GKCoordinates C (g × h)} [P.Presentation] (X : Representations P)
  (ε : G × H →* WithConv (C →ₐ[ℂ] ℂ))

set_option quotPrecheck false
local notation "ρ[" X "," ε "]" => (pointRepresentation (X).coaction).comp (ε)
local notation "A[" X "," ε "]" =>
  jointActionAlgebra (ρ[X, ε].comp (MonoidHom.inl G H)) ((X).action.comp (LieHom.inl ℂ g h))
local notation "B[" X "," ε "]" =>
  jointActionAlgebra (ρ[X, ε].comp (MonoidHom.inr G H)) ((X).action.comp (LieHom.inr ℂ g h))

/-- The original factor joint-action algebras commute for a product adjoint
action. Only its two mixed triviality identities are needed. -/
theorem product_jointActionAlgebras_smulCommClass
    (h₁ : ∀ k Y, atPoint (ε (k, 1)).ofConv P.adjoint (0, Y) = (0, Y))
    (h₂ : ∀ l Z, atPoint (ε (1, l)).ofConv P.adjoint (Z, 0) = (Z, 0)) :
    SMulCommClass A[X, ε] B[X, ε] X.V := by
  apply commute_jointActionAlgebras
  · intro k l
    change Commute (ρ[X, ε] (k, 1)) (ρ[X, ε] (1, l))
    change ρ[X, ε] (k, 1) * ρ[X, ε] (1, l) = ρ[X, ε] (1, l) * ρ[X, ε] (k, 1)
    rw [← map_mul, ← map_mul]
    simp
  · intro k Y
    apply LinearMap.ext
    intro m
    change atPoint (ε (k, 1)).ofConv X.coaction (X.action (0, Y) m) =
      X.action (0, Y) (atPoint (ε (k, 1)).ofConv X.coaction m)
    simpa only [h₁] using X.atPoint_action (ε (k, 1)).ofConv (0, Y) m
  · intro Z l
    apply Commute.symm
    apply LinearMap.ext
    intro m
    change atPoint (ε (1, l)).ofConv X.coaction (X.action (Z, 0) m) =
      X.action (Z, 0) (atPoint (ε (1, l)).ofConv X.coaction m)
    simpa only [h₂] using X.atPoint_action (ε (1, l)).ofConv (Z, 0) m
  · intro Z Y
    have he := X.action.map_lie (Z, 0) (0, Y)
    have hl : ⁅(Z, (0 : h)), ((0 : g), Y)⁆ = 0 := by ext <;> simp
    have hz : ⁅X.action (Z, 0), X.action (0, Y)⁆ = 0 := by
      rw [← he, hl, map_zero]
    exact sub_eq_zero.mp hz

/-- Irreducibility of the original product pair gives joint irreducibility
for its two factor joint-action algebras. -/
theorem product_jointActionAlgebras_irreducible
    (hε : SeparatingPointFamily fun k => (ε k).ofConv) (hX : X.IsIrreducible)
    (T : Submodule ℂ X.V)
    (hA : ∀ a : A[X, ε], ∀ m ∈ T, a • m ∈ T)
    (hB : ∀ b : B[X, ε], ∀ m ∈ T, b • m ∈ T) : T = ⊥ ∨ T = ⊤ := by
  let _ := X.coaction
  let S := subcomoduleOfSeparatingPoints (fun k => (ε k).ofConv) hε X.coaction T
    (fun ⟨k, l⟩ m hm => by
      have he : ρ[X, ε] (k, l) = ρ[X, ε] (k, 1) * ρ[X, ε] (1, l) := by
        rw [← map_mul]
        simp
      change ρ[X, ε] (k, l) m ∈ T
      rw [he]
      exact hA (jointActionCompactHom _ _ k) _ (hB (jointActionCompactHom _ _ l) m hm))
  have hL (Z : g × h) (m : X.V) (hm : m ∈ T) : X.action Z m ∈ T := by
    have he : Z = (Z.1, 0) + (0, Z.2) := by ext <;> simp
    rw [he, map_add, LinearMap.add_apply]
    exact T.add_mem
      (hA ⟨X.action (Z.1, 0), Algebra.subset_adjoin (Or.inr ⟨Z.1, rfl⟩)⟩ m hm)
      (hB ⟨X.action (0, Z.2), Algebra.subset_adjoin (Or.inr ⟨Z.2, rfl⟩)⟩ m hm)
  rcases hX.2 S hL with hs | hs
  · exact Or.inl (congrArg TauCeti.Subcomodule.toSubmodule hs)
  · exact Or.inr (congrArg TauCeti.Subcomodule.toSubmodule hs)

end ClassicalFPP
