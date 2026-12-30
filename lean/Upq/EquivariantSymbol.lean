import Upq.MatrixSymbol

/-! # Infinitesimal equivariance of the highest symbol -/

noncomputable section
namespace Upq.Kernel
open TensorPair Upq.Compact
variable {p q : ℕ}

/-- A covariant with two matrix factors. Its coefficient at X is an element
of (C* ⊗ C) ⊗ (C* ⊗ C). Invariance under the two diagonal general linear
groups is expressed by their Lie algebras, since both groups are connected. -/
def Covariant (L : Polynomial p q) : Prop :=
  ∀ (a b : Index p q), sign a = sign b → ∀ X i j l k,
    HasDerivAt (fun t : ℂ ↦ L (X + t • direction a b X) i j l k)
      (-(coupled (coupled (0 : Action p q ℂ)) a b (L X) i j l k)) 0

theorem PBW.covariant (n : ℕ) {B : Array p q} (hb : Invariant B) (hB : PBW.Filtered n B) :
    Covariant (PBW.top n B) := by
  intro a b hab X i j l k
  have h := congrArg (fun T : Array p q ↦ PBW.symbol n (T i j l k) X) (hb a b hab)
  have he : PBW.symbol n (ad a b (B i j l k)) X =
      -(coupled (coupled (0 : Action p q ℂ)) a b (PBW.top n B X) i j l k) := by
    apply eq_neg_of_add_eq_zero_left
    simp only [coupled_apply, Pi.add_apply, Pi.sub_apply, ite_apply, Pi.zero_apply, top,
      LinearMap.zero_apply, zero_add, map_sub, map_add, map_zero, apply_ite (PBW.symbol n)] at h ⊢
    exact (by convert h using 1; abel)
  rw [← he]
  exact PBW.equivariant (hB i j l k) a b X

end Upq.Kernel
