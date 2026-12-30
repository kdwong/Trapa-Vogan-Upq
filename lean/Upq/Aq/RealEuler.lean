import Upq.Aq.PrincipalTensor

/-! # Projection of the real induction formula -/
noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq.Pf
variable {p q n : ℕ} {G : UnitaryPair p q} {X Y Z : Representations.{0} G.pair}
  {I J : Columns} {A B : Virtual G} {L E : Multiset ℤ} {U V : SimpleObject G}

open Equiv
namespace Isotropic
open CompactWeights
variable {T : Exterior G}

/-- Ordinary principal induction at a dominant compact residual weight.
The tensor product is taken before projecting to any new character. -/
structure RealInduction (G : UnitaryPair p q) (T : Exterior G) where
  ind : ∀ h : ℕ, Perm (Fin q) → (AllSlots q h → ℤ) → Virtual G
  /-- Exterior tensor product, exact induction and the compact Pieri rule. -/
  tensor : ∀ {h}, q+h = p → ∀ σ (x : AllSlots q h → ℤ), Antitone (remaining p x) →
    ∀ m, T.tensor 1 m (ind h σ x) = ∑ b : AllSlots q h → Bool,
      if (∑ i, (b i).toNat) = m ∧ Antitone (remaining p (raiseBy x b))
      then ind h σ (raiseBy x b) else 0
  spectrum : ∀ {h}, q+h = p → ∀ σ (x : AllSlots q h → ℤ), Antitone (remaining p x) →
    Supported (ind h σ x) (enum x)
  /-- Composition factors of normalized principal series. -/
  series : ∀ {h}, q+h = p → ∀ σ (x : AllSlots q h → ℤ), remaining p x = 0 →
    ∀ {M : Representations.{0} G.pair}, G.Flag M (angular p x) (radial x) σ →
      Series G M (ind h σ x)
  /-- Compact Frobenius reciprocity, in the direction from an occurring
  type to a nonzero map onto the compact inducing datum. -/
  frobenius : ∀ {h} (hp : q+h = p) σ (x : AllSlots q h → ℤ), Antitone (remaining p x) →
    ∀ L E, L.card = p → E.card = q → mult G L E (ind h σ x) ≠ 0 →
      ∃ T, Covariant hp (angular p x) (typeOf p L) (typeOf q E)
        (typeOf h (enum (remaining p x))) T ∧ T ≠ 0


def RealInduction.selected (F : RealInduction G T) : Induction G (T.project 1) where
  ind := F.ind
  tensor := by
    intro h hp σ x hx m E
    have he := T.selected (χ := fun b ↦ enum (raiseBy x b)) (F.tensor hp σ x hx m)
      (fun b hb ↦ F.spectrum hp σ (raiseBy x b) hb.2) E
    rw [he]
    apply sum_congr rfl
    intro b _
    simp only [and_assoc, and_comm]
  quotient hp σ x hx _ hM := (F.series hp σ x hx hM).quotient
  frobenius := F.frobenius

end Isotropic
end Upq.Aq.Pf
