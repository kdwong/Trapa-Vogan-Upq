import Upq.Word

/-! # The trace theorem for the two diagonal general linear groups

Use the quiver with two vertices and one arrow for each of the four
blocks of each of X,Y,Z. A path is written by separating successive
occurrences of Y or Z by words in X and J. Both vertex projections are
linear combinations of I and J. The three degrees count X,Y,Z respectively. -/

noncomputable section
namespace Upq.Kernel

abbrev Triple (p q : ℕ) (V : Type) := Mat p q → Mat p q → Mat p q → V

inductive Path {p q : ℕ} : ℕ → ℕ → ℕ → Triple p q (Mat p q) → Prop
  | plain {n A} : Word n A → Path n 0 0 (fun X _ _ ↦ A X)
  | y {n m i j A F} : Word n A → Path m i j F →
      Path (n+m) (i+1) j (fun X Y Z ↦ A X * Y * F X Y Z)
  | z {n m i j A F} : Word n A → Path m i j F →
      Path (n+m) i (j+1) (fun X Y Z ↦ A X * Z * F X Y Z)

inductive Traces {p q : ℕ} : ℕ → ℕ → ℕ → Triple p q ℂ → Prop
  | constant (c : ℂ) : Traces 0 0 0 (fun _ _ _ ↦ c)
  | mul {n m i j k l A F} : Path n i j A → Traces m k l F →
      Traces (n+m) (i+k) (j+l) (fun X Y Z ↦ Matrix.trace (A X Y Z) * F X Y Z)

end Upq.Kernel

namespace Upq.External
open Upq.Kernel

/-- Le Bruyn–Procesi, the trace theorem for quiver invariants, in degree
(n,1,1). Here the invariant polynomial is tr(Y L(X)(Z)). The hypotheses
express its homogeneity in X and infinitesimal invariance of its coefficient
tensor. The graph has two vertices of dimensions p and q. See also Weyl,
The Classical Groups, Chapter II, and Craw–Yamagishi, arXiv:2312.08527. -/
axiom traceTheorem {p q n : ℕ} (L : Kernel.Polynomial p q)
    (hh : ∀ i j l k, Homogeneous n (fun X ↦ L X i j l k)) (he : Covariant L) :
    marked L ∈ Submodule.span ℂ {F | Traces n 1 1 F}

end Upq.External
