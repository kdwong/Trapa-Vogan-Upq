import Upq.RealPair

/-! # Two completions of the square for the degree-one form -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {S : Submodule ℂ V} {T : Submodule ℂ W} {H K B C D : Module.End ℂ V}
    {J Q : Module.End ℂ W} {F : V →ₗ[ℂ] W} {m : ℝ}

def insertedSquare (H K B : Module.End ℂ V) (m : ℝ) (p q : V) :=
  square (H*K) p + square H (B q - K p) - m*square (H*B) q

variable {p q : V} (hH : SymmetricOn S H) (hK : SymmetricOn S (H*K))
    (hB : SymmetricOn S (H*B))
    (hC : ∀ t ∈ S, C t = B t - (m:ℂ) • (t + K t))

include hC in
theorem difference_square (hp : p ∈ S) :
    square (H*C) p = square (H*B) p - m*(square H p + square (H*K) p) := by
  unfold square
  change pairRe H (C p) p = pairRe H (B p) p - m*(pairRe H p p + pairRe H (K p) p)
  rw [hC _ hp,pairRe_sub,pairRe_smul,pairRe_add]

include hH hK hC in
theorem inserted_forward (hp : p ∈ S) (hq : q ∈ S) (hk : K p ∈ S) (hb : B q ∈ S) :
    insertedSquare H K B m p q =
    square (H*K) (p-(m:ℂ) • q) + square H (B q - K p - (m:ℂ) • q) + m*square (H*C) q := by
  rw [insertedSquare,hK.sub_smul hp hq,hH.sub_smul (S.sub_mem hb hk) hq,
    difference_square hC hq,pairRe_sub]
  change _ = square (H*K) p + m^2*square (H*K) q - 2*m*pairRe H (K p) q +
    (square H (B q-K p) + m^2*square H q - 2*m*(square (H*B) q - pairRe H (K p) q)) +
      m*(square (H*B) q - m*(square H q + square (H*K) q))
  ring

include hB hC in
theorem inserted_backward (hp : p ∈ S) (hq : q ∈ S) (he : B q = p + K p) :
    square (H*C) p = square (H*B) (p-(m:ℂ) • q) + m*insertedSquare H K B m p q := by
  rw [difference_square hC hp,hB.sub_smul hp hq,hB.real hp hq,insertedSquare,he,
    add_sub_cancel_right]
  have hh : pairRe (H*B) q p = square H p + square (H*K) p := by
    change pairRe H (B q) p = pairRe H p p + pairRe H (K p) p
    rw [he,pairRe_add]
  rw [hh]
  ring

end Upq.Hermitian
