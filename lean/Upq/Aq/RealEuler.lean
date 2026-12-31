import Upq.Aq.RealGrowth
import Upq.Aq.RealSpectrum
import Upq.Aq.RealDifferential

/-! # Exterior tensor products and projection of principal series -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

/-- Finite-length principal induction from a character on each paired
line and a simple residual compact representation. The choices of
paired coordinate axes give realizations of the same module. -/
def PrincipalSeries (G : UnitaryPair p q) : Prop :=
  ∀ {h}, q+h = p → ∀ (σ : Perm (Fin q)) (x : AllSlots q h → ℤ), Antitone (remaining p x) →
    ∃ M : Representations.{0} G.pair, (∃ A, Series G M A) ∧
      ∀ a : Axial p q h, Nonempty (Induced a σ (Fibre.standard p σ x) M)

/-- The scalar compact picture and the two defining exterior actions
suffice for all dominant integral residual parameters. -/
theorem principalSeries (T : Exterior G) : PrincipalSeries G := by
  intro h hp σ x hx
  obtain ⟨M,A,hA,⟨H⟩⟩ := Realized.all T hp (axes hp) σ hx
  exact ⟨M,⟨A,hA⟩,fun a ↦ H.change a⟩

theorem PrincipalSeries.classes (hs : PrincipalSeries G) :
    ∃ I : ∀ h, Perm (Fin q) → (AllSlots q h → ℤ) → Virtual G,
      ∀ {h} (a : Axial p q h) σ, SimpleInduction a σ (I h σ) := by
  have he (h : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) :
      ∃ A : Virtual G, ∀ a : Axial p q h, Antitone (remaining p x) →
        ∃ M : Representations.{0} G.pair, Series G M A ∧ Nonempty (Induced a σ (Fibre.standard p σ x) M) := by
    by_cases ht : q+h = p ∧ Antitone (remaining p x)
    · obtain ⟨M,⟨A,hA⟩,hM⟩ := hs ht.1 σ x ht.2
      exact ⟨A,fun a _ ↦ ⟨M,hA,hM a⟩⟩
    exact ⟨0,fun a ha ↦ False.elim (ht ⟨a.count,ha⟩)⟩
  choose I hi using he
  exact ⟨I,fun {h} a σ x ↦ hi h σ x a⟩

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

theorem SimpleInduction.pieri {a : Axial p q h} {I : (AllSlots q h → ℤ) → Virtual G}
    (hi : SimpleInduction a σ I) (T : Exterior G) (hx : Antitone (remaining p x)) (m : ℕ) :
    T.tensor 1 m (I x) = ∑ b : AllSlots q h → Bool,
      if (∑ i, (b i).toNat) = m ∧ Antitone (remaining p (raiseBy x b))
      then I (raiseBy x b) else 0 := by
  rw [hi.exterior T hx m,WeylTensor.pieri,map_sum]
  apply sum_congr rfl
  intro s _
  let E := evalInd p σ I
  have he : x + WeylTensor.shift 1 s = raiseBy x s := by
    funext i
    simp [WeylTensor.shift,raiseBy]
  rw [he,apply_ite (evalInd p σ I),map_zero]
  by_cases hs : (∑ i, (s i).toNat) = m
  · simp only [hs,if_true,true_and]
    split
    · next ha => exact eval_numerator σ I ha
    · next hn =>
      obtain ⟨i,j,hij,heq⟩ := wall hx s hn
      exact collision blocks _ E (show Sum.inr i ≠ (Sum.inr j : AllSlots q h) by
        simpa using hij) rfl heq
  rw [if_neg hs,if_neg (fun h ↦ hs h.1)]

theorem PrincipalSeries.induction (hs : PrincipalSeries G) (T : Exterior G) :
    Nonempty (Induction G (T.project 1)) := by
  obtain ⟨I,hi⟩ := hs.classes
  refine ⟨I,?_,?_,?_⟩
  · intro h hp σ x hx m E
    have hI := hi (axes hp) σ
    have ho (y : AllSlots q h → ℤ) (hy : Antitone (remaining p y)) :
        Supported (I h σ y) (enum y) := by
      obtain ⟨_,hM,⟨H⟩⟩ := hI y hy
      exact supported_of_spectrum hM (H.spectrum hy)
    rw [T.selected (χ := fun b ↦ enum (raiseBy x b)) (hI.pieri T hx m)
      (fun _ hb ↦ ho _ hb.2) E]
    apply sum_congr rfl
    intro b _
    simp only [and_assoc,and_comm]
  · intro h hp σ x hx M F
    obtain rfl : h = p-q := by omega
    exact (line_series F (hi F.a σ) hx).quotient
  intro h hp σ x hx L E _ _ hm
  obtain ⟨_,hM,⟨H⟩⟩ := hi (axes hp) σ x hx
  exact H.frobenius hp hM hm

end Upq.Aq.Pf.Isotropic
end
