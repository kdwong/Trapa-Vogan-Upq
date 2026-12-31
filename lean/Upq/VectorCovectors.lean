import Upq.Contractions
import Upq.GradedSpan

/-! # The invariant polynomials on vectors and covectors -/

noncomputable section
namespace Upq
open Kernel Kernel.Contractions

/-- After the upper block has been deleted, traces reduce to products
of entries of D and CB. -/
theorem External.contractionGenerators {p n r : ℕ} {f : Mat p n → ℂ} (hf : Homogeneous r f)
    (he : ∀ X, f (eraseUpper X) = f X)
    (hi : ∀ (a b : Fin p) (X : Mat p n),
      HasDerivAt (fun t : ℂ ↦ f (X + t • direction (.inl a) (.inl b) X)) 0 0) :
    f ∈ Submodule.span ℂ {g | ∃ d, Contracted d g} := by
  let L (X : Mat p n) (_ : Fin r) := eraseUpper X
  have hL : f ∈ LinearMap.range (Invariant.coefficient L) := by
    have h := hf.monomials eraseUpper (LinearMap.range (Invariant.coefficient L))
      (fun _ ↦ 1) (fun i j ↦ by simpa only [one_mul] using Invariant.entry_product L i j)
    simpa only [he,one_mul] using h
  obtain ⟨C,hc,hf'⟩ := Invariant.invariant_coefficient lower_closed upper_adj lower_central
    hL (by
      intro E h X
      obtain ⟨a,b,rfl⟩ := h
      exact ⟨fun t ↦ X + t • direction (.inl a) (.inl b) X,
        fun t _ ↦ erase_direction a b X t,hi a b X⟩)
  rw [← hf']
  exact Invariant.expand (Contractions.ring p n) Chain (constant _) (fun _ _ ↦ Chain.mul)
    (fun _ ha _ hb ↦ product ha.trace hb) (L := L) (fun _ _ h ↦ Chain.letter h) hc

/-- The homogeneous first fundamental theorem, including the zero polynomial. -/
theorem External.vectorCovectors {p n r : ℕ} {f : Mat p n → ℂ} (hf : Homogeneous r f)
    (he : ∀ X, f (eraseUpper X) = f X)
    (hi : ∀ (a b : Fin p) (X : Mat p n),
      HasDerivAt (fun t : ℂ ↦ f (X + t • direction (.inl a) (.inl b) X)) 0 0) :
    Contracted r f := by
  let T (t : ℂ) : (Mat p n → ℂ) →ₗ[ℂ] (Mat p n → ℂ) :=
    ⟨⟨fun g X ↦ g (t • X), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have h := graded_span T (fun d ↦ {g | Contracted d g})
    (fun d g hg t ↦ funext (Contracted.homogeneous hg |>.rescale t))
    (n := r) (z := f) (fun t ↦ funext (hf.rescale t))
    (External.contractionGenerators hf he hi)
  clear hf he hi
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact .zero _
  | add _ _ _ _ h k => exact h.add k
  | smul a g _ h =>
    have hs := (Contracted.scalar a).mul h
    rw [zero_add] at hs
    exact hs

end Upq
