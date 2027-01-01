import Upq.GridEuler

/-! # Lowest-degree multiplicity spaces of the target compact group -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

def offset (p q : ℕ) (η : Dominant r s) (k : Index r s) :=
  entry η.val k - entry (vacuum r s 0 (q-p)) k

def Upper (η : Dominant r s) (f : Poly p q r s) : Prop :=
  ∀ k l, Precedes k l → col k l f =
    (if k = l then (offset p q η k : ℂ) else 0) • f

def lowest (p q : ℕ) (η : Dominant r s) : Submodule ℂ (Poly p q r s) where
  carrier := {f | euler p q r s f = (degree 0 (q-p) η.val : ℂ) • f ∧ Upper η f}
  zero_mem' := by
    refine ⟨by simp,fun k l h ↦ ?_⟩
    rw [col_decomposition _ _ (same_row h)]
    simp
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,h'⟩
    refine ⟨by rw [map_add,hf,hg,smul_add],?_⟩
    intro k l hp
    rw [col_decomposition _ _ (same_row hp),map_add,map_add,add_sub_add_comm,
      ← col_decomposition _ _ (same_row hp),← col_decomposition _ _ (same_row hp),
      h _ _ hp,h' _ _ hp,smul_add]
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    refine ⟨?_,?_⟩
    · refine ((euler p q r s).toLinearMap.map_smul c f).trans ?_
      change c • euler p q r s f = _
      rw [hf,smul_comm]
    · intro k l hp
      have e := congrArg (fun x ↦ c • x) (h k l hp)
      rw [col_decomposition _ _ (same_row hp),smul_sub,smul_comm c] at e
      rw [col_decomposition _ _ (same_row hp)]
      exact ((congrArg₂ (· - ·) ((second _ _ _ k l).toLinearMap.map_smul c f)
        ((second _ _ _ l k).toLinearMap.map_smul c f))).trans e

theorem lowest_iff (η : Dominant r s) (f : Poly p q r s) :
    f ∈ lowest p q η ↔ Homogeneous (degree 0 (q-p) η.val) f ∧ Upper η f := by
  rw [degree_iff]
  rfl

theorem first_stable (p q : ℕ) (η : Dominant r s) (t : Prop) :
    Stable (action (first r s t)) (lowest p q η) := by
  rintro i j h f ⟨hd,hf⟩
  change first r s t i j f ∈ _
  refine ⟨?_,?_⟩
  · rw [first_degree,hd]
    exact (first r s t i j).toLinearMap.map_smul _ _
  intro k l e
  rw [col_decomposition _ _ (same_row e),← mixed t True i j k l h (same_row e),
    ← mixed t False i j l k h (same_row e).symm,← map_sub,← col_decomposition _ _ (same_row e),
    hf _ _ e]
  exact (first r s t i j).toLinearMap.map_smul _ _

theorem plus_stable (p q : ℕ) (η : Dominant r s) (a b : ℤ) :
    Stable (plus p q r s a b) (lowest p q η) := fun i j h f hf ↦
  (lowest p q η).add_mem (first_stable p q η True i j h f hf) ((lowest p q η).smul_mem _ hf)

theorem minus_stable (p q : ℕ) (η : Dominant r s) :
    Stable (minus p q r s) (lowest p q η) := fun i j h f hf ↦
  (lowest p q η).neg_mem (first_stable p q η False j i h.symm f hf)

end Upq.Oscillator.Grid
end
