import Upq.ErasedSymbol

/-! # The first fundamental theorem for vectors and covectors

The moving vertex has dimension p. The stationary vertex of dimension n
has a loop, and the two remaining arrows join the vertices in opposite
directions. The upper block has been removed. -/

noncomputable section
namespace Upq
namespace Kernel
variable {p n : ℕ}

inductive Contracted : ℕ → (Mat p n → ℂ) → Prop
  | scalar (c : ℂ) : Contracted 0 (fun _ ↦ c)
  | zero (r : ℕ) : Contracted r (fun _ ↦ 0)
  | lower (i j : Fin n) : Contracted 1 (fun X ↦ X (.inr j) (.inr i))
  | pair (i j : Fin n) : Contracted 2 (fun X ↦
      ∑ a : Fin p, X (.inl a) (.inr i) * X (.inr j) (.inl a))
  | add {r f g} : Contracted r f → Contracted r g → Contracted r (fun X ↦ f X + g X)
  | mul {r m f g} : Contracted r f → Contracted m g → Contracted (r+m) (fun X ↦ f X * g X)

end Kernel
open Kernel

/-- Weyl's first fundamental theorem for GL(p), in homogeneous degree r.
Equivalently, apply Craw–Yamagishi, arXiv:2312.08527, Theorem 2.2, to
the two-vertex quiver above. The polynomials depend on n vectors,
n covectors, and n² scalar variables. Infinitesimal invariance suffices
because GL(p) is connected. -/
axiom External.vectorCovectors {p n r : ℕ} {f : Mat p n → ℂ} (hf : Homogeneous r f)
    (he : ∀ X, f (eraseUpper X) = f X)
    (hi : ∀ (a b : Fin p) (X : Mat p n),
      HasDerivAt (fun t : ℂ ↦ f (X + t • direction (.inl a) (.inl b) X)) 0 0) :
    Contracted r f

end Upq
