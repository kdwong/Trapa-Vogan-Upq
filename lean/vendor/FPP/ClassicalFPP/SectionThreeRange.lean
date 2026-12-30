import ClassicalFPP.SectionThreeSpectral
import ClassicalFPP.WeaklyGoodRealization

noncomputable section

namespace ClassicalFPP.SectionThree

/-- The possible off-Levi coroot expressions for an initial unitary factor.
The two terminal expressions occur in types B and C, respectively. -/
inductive OffLeviExpression {ι : Type*} (I : Set ι)
  | difference (i j : ι) (hi : i ∈ I) (hj : j ∉ I)
  | sumMixed (i j : ι) (hi : i ∈ I) (hj : j ∉ I)
  | sumInternal (i j : ι) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
  | shortB (i : ι) (hi : i ∈ I)
  | longC (i : ι) (hi : i ∈ I)

def OffLeviExpression.eval {ι : Type*} {I : Set ι} (lam : ι → ℝ) :
    OffLeviExpression I → ℝ
  | .difference i j _ _ => lam i - lam j
  | .sumMixed i j _ _ => lam i + lam j
  | .sumInternal i j _ _ _ => lam i + lam j
  | .shortB i _ => 2 * lam i
  | .longC i _ => lam i

/-- Every listed off-Levi coroot is strictly positive on a separated segment. -/
theorem offLeviExpression_pos {ι : Type*} {I : Set ι} (lam : ι → ℝ) {ℓ h : ℝ}
    (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ I, h ≤ lam i) (hlow : ∀ j ∉ I, |lam j| ≤ ℓ)
    (β : OffLeviExpression I) : 0 < β.eval lam := by
  obtain ⟨hmixed, hinternal, hB, hC⟩ :=
    separated_pairing_bounds lam I hh hlh hhigh hlow
  cases β with
  | difference i j hi hj => exact (sub_pos.mpr hlh).trans_le (hmixed i hi j hj).1
  | sumMixed i j hi hj => exact (sub_pos.mpr hlh).trans_le (hmixed i hi j hj).2
  | sumInternal i j hi hj _ =>
      have := hinternal i hi j hj
      change 0 < lam i + lam j
      linarith
  | shortB i hi => exact hB i hi
  | longC i hi => exact hC i hi

open LieAlgebra
open scoped TensorProduct

universe a v

variable {A₀ B : Type a} {g₀ ι : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}

/-- Lemma 3.4 for an actual theta-stable parabolic and its actual shifted
coroot pairings. The identification with the classical coordinate expressions
is a hypothesis, so inequalities alone do not assert an induced realization. -/
theorem separated_initial_segment_good_range
    (Q : ProperThetaStableParabolic P B) (param : Module.Dual ℂ Q.C.h)
    (I : Set ι) (lam : ι → ℝ) {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ I, h ≤ lam i) (hlow : ∀ j ∉ I, |lam j| ≤ ℓ)
    (hexpr : ∀ β, ∃ e : OffLeviExpression I, Q.shiftedPairing param β = e.eval lam) :
    ∀ β, 0 < Q.shiftedPairing param β := by
  intro β
  obtain ⟨e, he⟩ := hexpr β
  rw [he]
  exact offLeviExpression_pos lam hh hlh hhigh hlow e

/-- For a full unitary Levi, positivity of the signed coordinates suffices:
there are no mixed off-Levi roots. -/
theorem full_unitary_offLeviExpression_pos (lam : ι → ℝ) (hpos : ∀ i, 0 < lam i)
    (β : OffLeviExpression (Set.univ : Set ι)) : 0 < β.eval lam := by
  cases β with
  | difference _ _ _ hj => exact False.elim (hj (Set.mem_univ _))
  | sumMixed _ _ _ hj => exact False.elim (hj (Set.mem_univ _))
  | sumInternal i j _ _ _ => exact add_pos (hpos i) (hpos j)
  | shortB i _ =>
      change 0 < 2 * lam i
      linarith [hpos i]
  | longC i _ => exact hpos i

/-- Lemma 3.5, after identifying the actual off-Levi coroots and supplying
the terminal absolute-coordinate bound. The latter is 2a_n > 1 in type B
and a_(n-1) + a_n > 1 in type D. -/
theorem terminal_full_unitary_good_range
    (Q : ProperThetaStableParabolic P B) (param : Module.Dual ℂ Q.C.h)
    {n : ℕ} (s : Fin (n + 1) → ℝ) (hnonzero : ∀ i, s i ≠ 0)
    (hterminal : ∀ i j, i ≠ j → 1 < |s i| + |s j|)
    (hstep : ∀ i : Fin n, |s i.succ - s i.castSucc| ≤ 1)
    (hpositive : ∃ i, 0 < s i)
    (hexpr : ∀ β, ∃ e : OffLeviExpression (Set.univ : Set (Fin (n + 1))),
      Q.shiftedPairing param β = e.eval s) :
    ∀ β, 0 < Q.shiftedPairing param β := by
  have hpos := terminal_chain_positive s hnonzero hterminal hstep hpositive
  intro β
  obtain ⟨e, he⟩ := hexpr β
  rw [he]
  exact full_unitary_offLeviExpression_pos s hpos e

end ClassicalFPP.SectionThree
