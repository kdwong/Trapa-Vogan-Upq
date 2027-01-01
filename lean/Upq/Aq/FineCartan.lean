import Upq.Aq.ThetaInduction
import Upq.Aq.ThetaWeights

/-! # Fine compact types for a quasisplit unitary Levi -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Vogan.Data
variable {p q : ℕ} (D : Data p q)

/-- Before choosing a fine compact type, a and b denote any extension
of the compact Cartan character to the two determinants. On paired
circles only the sum a+b is specified. On a residual circle the
differential is the restriction of the same central functional. -/
structure Cartan : Prop where
  nonempty : ∀ k, 0 < D.r k + D.s k
  rows : ∀ k, (univ.filter fun i ↦ D.top i = k).card = D.r k
  columns : ∀ k, (univ.filter fun i ↦ D.bottom i = k).card = D.s k
  top : Antitone D.top
  bottom : Antitone D.bottom
  abelian : ∀ k, ∀ X Y : Matrix (Fin (D.r k + D.s k - 2 * min (D.r k) (D.s k)))
    (Fin (D.r k + D.s k - 2 * min (D.r k) (D.s k))) ℂ, X * Y = Y * X
  upper : ∀ k, D.s k < D.r k → 2 * D.a k = D.angular k
  lower : ∀ k, D.r k < D.s k → 2 * D.b k = D.angular k
  positive : StrictMono D.lambda
  negative : ∀ k, Monotone fun i ↦ -D.t k i
  chamber : ∀ k i, -D.t k i ≤ 0

theorem Cartan.quasisplit {D : Data p q} (h : D.Cartan) (k) : D.Quasisplit k := by
  intro i j
  by_contra hn
  have e := h.abelian k (Matrix.single i i 1) (Matrix.single i j 1)
  rw [Matrix.single_mul_single_same,Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hn)] at e
  simpa using congrFun (congrFun e i) j

/-- The highest weights on the compact rows of the Levi. -/
structure CompactRows where
  x : ∀ k, Fin (D.r k) → ℤ
  y : ∀ k, Fin (D.s k) → ℤ

namespace CompactRows
variable {D} (A : D.CompactRows)

/-- Vogan, Definition 4.3.9(a) and Theorem 4.3.16(b), restricted to
the weights in the compact Weyl orbit of a highest weight. Independent
row permutations give the same restriction to the compact Cartan
because the split Weyl group fixes the fine Cartan character. -/
structure Fine : Prop where
  paired : ∀ k (σ : Equiv.Perm (Fin (D.r k))) (τ : Equiv.Perm (Fin (D.s k)))
    (i : Fin (min (D.r k) (D.s k))),
    A.x k (σ (i.castLE (min_le_left _ _))) +
      A.y k (τ (i.castLE (min_le_right _ _))) = D.angular k
  upper : ∀ k (σ : Equiv.Perm (Fin (D.r k))) (i : Fin (D.r k)),
    D.s k ≤ i.val → A.x k (σ i) = D.a k
  lower : ∀ k (τ : Equiv.Perm (Fin (D.s k))) (i : Fin (D.s k)),
    D.r k ≤ i.val → A.y k (τ i) = D.b k
  real : ∀ k (i : Fin (min (D.r k) (D.s k))),
    let v := A.x k (i.castLE (min_le_left _ _)) - A.y k (i.castLE (min_le_right _ _))
    v = 0 ∨ v = 1 ∨ v = -1

/-- A single pair of coordinates suffices to compare every upper
coordinate with every lower coordinate in the same factor. -/
theorem Fine.cross {A : D.CompactRows} (h : A.Fine) (k)
    (i : Fin (D.r k)) (j : Fin (D.s k)) : A.x k i + A.y k j = D.angular k := by
  let a : Fin (min (D.r k) (D.s k)) := ⟨0,by have := i.isLt; have := j.isLt; omega⟩
  simpa only [Equiv.swap_apply_left] using h.paired k
    (Equiv.swap (a.castLE (min_le_left _ _)) i)
    (Equiv.swap (a.castLE (min_le_right _ _)) j) a

/-- The fine highest weight is constant on each row. On an empty
row the determinant exponent is chosen to equal that on the other. -/
theorem Fine.characters {A : D.CompactRows} (h : A.Fine) (k) :
    ∃ a b : ℤ, (∀ i, A.x k i = a) ∧ (∀ i, A.y k i = b) ∧
      a + b = D.angular k ∧ (∀ _ : Fin (min (D.r k) (D.s k)), |a-b| ≤ 1) ∧
      (D.s k < D.r k → a = D.a k) ∧ (D.r k < D.s k → b = D.b k) := by
  by_cases hp : 0 < min (D.r k) (D.s k)
  · let u : Fin (min (D.r k) (D.s k)) := ⟨0,hp⟩
    let i := u.castLE (min_le_left _ _)
    let j := u.castLE (min_le_right _ _)
    refine ⟨A.x k i,A.y k j,fun l ↦ add_right_cancel ((h.cross k l j).trans
      (h.cross k i j).symm),fun l ↦ add_left_cancel ((h.cross k i l).trans
      (h.cross k i j).symm),h.cross k i j,?_,?_,?_⟩
    · intro _
      have he : A.x k i - A.y k j = 0 ∨ A.x k i - A.y k j = 1 ∨
          A.x k i - A.y k j = -1 := h.real k u
      exact abs_le.mpr (by omega)
    · intro hk
      let l : Fin (D.r k) := ⟨D.s k,hk⟩
      simpa only [Equiv.swap_apply_left] using h.upper k (Equiv.swap l i) l (le_refl _)
    intro hk
    let l : Fin (D.s k) := ⟨D.r k,hk⟩
    simpa only [Equiv.swap_apply_left] using h.lower k (Equiv.swap l j) l (le_refl _)
  exact ⟨D.a k,D.b k,fun i ↦ h.upper k 1 i (by omega),fun i ↦ h.lower k 1 i (by omega),
    rfl,fun i ↦ by have := i.isLt; omega,fun _ ↦ rfl,fun _ ↦ rfl⟩

end CompactRows
end Upq.Aq.Vogan.Data
end
