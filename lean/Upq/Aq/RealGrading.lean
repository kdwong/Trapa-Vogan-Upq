import Upq.Aq.RealFibre

/-! # An extremal torus weight in a real parabolic representation -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

namespace Fibre
variable {D : Units q h V}

def paired (x : AllSlots q h → ℤ) : Pos q → ℤ := fun i ↦ x (.inl i)

def totalHeight (x : AllSlots q h → ℤ) : ℤ :=
  ∑ i, (i.val : ℤ) * x (rest i)

theorem height_move (x : AllSlots q h → ℤ) (i j : Fin h) :
    totalHeight (move x (rest i) (rest j)) = totalHeight x + i.val - j.val := by
  simp [totalHeight,move,rest,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib]

def weights (D : Units q h V) : Set (AllSlots q h → ℤ) :=
  {x | ∃ v, WeightVector D x v ∧ v ≠ 0}

theorem weights_finite [FiniteDimensional ℂ V] (D : Units q h V) : (weights D).Finite := by
  let T := fun i ↦ {a : ℤ | (D i i).HasEigenvalue (a : ℂ)}
  have ht (i) : (T i).Finite :=
    (D i i).finite_hasEigenvalue.preimage (Int.cast_injective (α := ℂ)).injOn
  refine (Set.Finite.pi' ht).subset ?_
  rintro γ ⟨v,hv,hv₀⟩ i
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hv i),hv₀⟩)

theorem Integral.weights_nonempty [Nontrivial V] (hd : Integral σ D) : (weights D).Nonempty := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  by_contra e
  apply hv
  refine (show Submodule.span ℂ _ ≤ (⊥ : Submodule ℂ V) from ?_) (hd.span v)
  apply Submodule.span_le.mpr
  rintro w ⟨γ,hw⟩
  exact (show w = 0 from by_contra fun hn ↦ e ⟨γ,w,hw,hn⟩)

/-- The grade is zero on the residual coordinates. -/
def degree (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) :=
  ∑ i : Pos q, (level σ (Sum.inl i : AllSlots q h) - q) * x (.inl i)

theorem degree_move (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) (i j : AllSlots q h) :
    degree σ (move x i j) = degree σ x + level σ i - level σ j := by
  have e (a : AllSlots q h) : (∑ k : Pos q,
      (level σ (Sum.inl k : AllSlots q h) - q) * (if Sum.inl k = a then 1 else 0)) =
      level σ a - q := by
    rcases a with a|a
    · simp
    · simp [level]
  simp only [degree,move,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,e]
  ring

/-- On a maximal grade, select a highest vector for the residual
compact factor. All nilradical images have strictly smaller grade. -/
theorem Integral.extreme [FiniteDimensional ℂ V] [Nontrivial V] (hd : Integral σ D) :
    ∃ (x : AllSlots q h → ℤ) (v : V), WeightVector D x v ∧ v ≠ 0 ∧
      (∀ i j : Fin h, i < j → D (rest i) (rest j) v = 0) ∧
      (∀ a ∈ weights D, degree σ a ≤ degree σ x) := by
  obtain ⟨b,hb,hm⟩ := Set.exists_max_image _ (degree σ) (weights_finite D) hd.weights_nonempty
  let S := {a ∈ weights D | degree σ a = degree σ b}
  obtain ⟨x,⟨⟨v,hv,hn⟩,he⟩,hx⟩ := Set.exists_min_image S totalHeight
    ((weights_finite D).subset (fun _ h ↦ h.1)) ⟨b,hb,rfl⟩
  refine ⟨x,v,hv,hn,?_,fun a ha ↦ (hm a ha).trans_eq he.symm⟩
  intro i j hij
  by_contra hy
  have ht := hx _ ⟨⟨_,hd.shift (rest i) (rest j) le_rfl _ _ hv,hy⟩,
    by rw [degree_move,he]; exact add_sub_cancel_right _ _⟩
  rw [height_move] at ht
  omega

end Fibre

end Upq.Aq.Pf.Isotropic
end
