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

/-- The two weights on each isotropic line are separate one-dimensional
factors. Only the residual compact coordinates can be permuted. -/
def blocks {q h : ℕ} : AllSlots q h → Option (Fin q ⊕ Fin q) :=
  Sum.elim some (fun _ ↦ none)

open WeylTensor in
/-- The normalized induction operation on residual Weyl numerators.
Its tensor identity is multiplication by the finite character on the
inducing torus. -/
structure PrincipalOperation (G : UnitaryPair p q) (T : Exterior G) where
  ind : ∀ h : ℕ, Perm (Fin q) → (AllSlots q h → ℤ) → Virtual G
  character : ∀ {h}, q+h = p → ∀ σ : Perm (Fin q),
    ∃ E : RingOf (AllSlots q h) →+ Virtual G, ∀ x, Antitone (remaining p x) →
      E (numerator blocks x) = ind h σ x ∧
      ∀ m, T.tensor 1 m (E (numerator blocks x)) = E (numerator blocks x * exterior 1 m)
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

namespace PrincipalOperation
open WeylTensor
variable {h : ℕ}

/-- An exterior weight can violate dominance only by making two
consecutive shifted coordinates equal. -/
theorem wall {x : AllSlots q h → ℤ} (hx : Antitone (remaining p x))
    (s : AllSlots q h → Bool) (hn : ¬ Antitone (remaining p (raiseBy x s))) :
    ∃ i j : Fin h, i ≠ j ∧ raiseBy x s (.inr i) = raiseBy x s (.inr j) := by
  have he : ∃ i j : Fin h, i.val+1 = j.val ∧
      remaining p (raiseBy x s) i < remaining p (raiseBy x s) j := by
    by_contra! hh
    apply hn
    cases h with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ h => exact Fin.antitone_iff_succ_le.mpr fun i ↦ hh _ _ rfl
  obtain ⟨i,j,hij,ht⟩ := he
  refine ⟨i,j,by omega,?_⟩
  have hv := hx (show i ≤ j by omega)
  simp only [remaining,raiseBy] at hv ht ⊢
  cases h₁ : s (.inr i) <;> cases h₂ : s (.inr j) <;>
    simp [h₁,h₂] at ht ⊢ <;> omega

def induction (M : PrincipalOperation G T) : RealInduction G T where
  ind := M.ind
  spectrum := M.spectrum
  series := M.series
  frobenius := M.frobenius
  tensor := by
    intro h hp σ x hx m
    obtain ⟨E,hE⟩ := M.character hp σ
    rw [← (hE x hx).1,(hE x hx).2,pieri,map_sum]
    apply sum_congr rfl
    intro s _
    have he : x + WeylTensor.shift 1 s = raiseBy x s := by
      funext i
      simp [WeylTensor.shift,raiseBy]
    rw [he,apply_ite E,map_zero]
    by_cases hs : (∑ i, (s i).toNat) = m
    · simp only [hs,if_true,true_and]
      split
      · next ha => exact (hE _ ha).1
      · next hn =>
        obtain ⟨i,j,hij,heq⟩ := wall hx s hn
        exact collision blocks _ E (show Sum.inr i ≠ (Sum.inr j : AllSlots q h) by
          simpa using hij) rfl heq
    rw [if_neg hs,if_neg (fun h ↦ hs h.1)]

end PrincipalOperation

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