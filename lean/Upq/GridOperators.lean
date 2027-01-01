import Upq.GridTranspose

/-! # Generation in polynomial coordinates with an integral vacuum character -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {e : Poly p q r s ≃ₗ[ℂ] V} {E : Action p q V} {T : Action r s V} {u v : ℤ}

def Rows (e : Poly p q r s ≃ₗ[ℂ] V) (E : Action p q V) (u v : ℤ) : Prop :=
  ∀ i j, sign i = sign j → ∀ f, E i j (e f) =
    e (row i j f + (if i = j then (entry (Upq.vacuum p q u v) i : ℂ) else 0) • f)

def ColumnsAct (e : Poly p q r s ≃ₗ[ℂ] V) (T : Action r s V) : Prop :=
  ∀ i j, sign i ≠ sign j → ∀ f, T i j (e f) = e (cross p q i j f)

def diffWeight (u v : ℤ) (μ : Dominant p q) (i : Index p q) :=
  entry μ.val i - entry (Upq.vacuum p q u v) i

theorem Rows.highest_iff (h : Rows e E u v) (μ : Dominant p q) (f) :
    e f ∈ highest E μ ↔ f ∈ upperRows r s (diffWeight u v μ) := by
  change (∀ i j, Precedes i j → _ = _ • e f) ↔ ∀ i j, Precedes i j → _ = _ • f
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hij
  rw [h i j (same_row hij),← map_smul,e.injective.eq_iff]
  by_cases he : i = j
  · rw [if_pos he,if_pos he,if_pos he,diffWeight,Complex.ofReal_sub,sub_smul,eq_sub_iff_add_eq]
  · simp [he]

theorem Rows.generate (h : Rows e E u v) (ht : ColumnsAct e T)
    (hc : ∀ i j, sign i ≠ sign j → Intertwines E E (T i j))
    (μ : Dominant p q) (M : Submodule ℂ V)
    (hm : ∀ f, e f ∈ highest E μ → Homogeneous (degree u v μ.val) f → e f ∈ M)
    (hs : ∀ i j, sign i ≠ sign j → ∀ x ∈ M, T i j x ∈ M) : highest E μ ≤ M := by
  have hv : Invariant p q r s (upperRows r s (diffWeight u v μ)) := by
    intro i j hij f hf
    rw [← h.highest_iff,← ht _ _ hij]
    exact (hc i j hij).map_highest ((h.highest_iff _ _).mpr hf)
  have hn : Invariant p q r s (M.comap e.toLinearMap) := by
    intro i j hij f hf
    change e _ ∈ M
    rw [← ht _ _ hij]
    exact hs i j hij _ hf
  have hi : layer p q r s (∑ i, |diffWeight u v μ i|) ⊓
      upperRows r s (diffWeight u v μ) ≤ M.comap e.toLinearMap :=
    fun f hf ↦ hm f ((h.highest_iff _ _).mpr hf.2) ((mem_layer _ _).mp hf.1)
  intro x hx
  obtain ⟨f,rfl⟩ := e.surjective x
  exact Grid.generate hv hn hi ((h.highest_iff _ _).mp hx)

end Upq.Oscillator.Grid
end
