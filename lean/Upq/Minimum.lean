import Upq.PhiNorm
import Upq.Containment

/-! # The lowest type in Lemma 3.3 -/

noncomputable section
open ClassicalFPP Finset
namespace Upq

variable {p q r s : ℕ}

/-- The four lengths allowed by the dimensions of E and F in (9).
The constant lower entries are q−p. -/
def Fits (p q : ℕ) (η : UnitaryWeight r s) : Prop :=
  (∀ i, 0 < η.top i → i.val < p) ∧
  (∀ i, η.top i < 0 → r - q ≤ i.val) ∧
  (∀ j, (q : ℝ) - p < η.bottom j → j.val < q) ∧
  (∀ j, η.bottom j < (q : ℝ) - p → s - p ≤ j.val)

theorem square_le_of_between (x y z c : ℝ) (h : min y z ≤ x ∧ x ≤ max y z)
    (hp : z < y → 0 ≤ z + c) (hn : y < z → z + c ≤ 0) :
    (x+c)^2 ≤ (y+c)^2 := by
  rcases lt_trichotomy z y with hzy | hzy | hzy
  · rw [min_eq_right hzy.le, max_eq_left hzy.le] at h
    exact pow_le_pow_left₀ (by linarith [hp hzy]) (by linarith) _
  · rw [hzy, min_self, max_self] at h
    rw [le_antisymm h.2 h.1]
  · rw [min_eq_left hzy.le, max_eq_right hzy.le] at h
    rw [← neg_sq (x+c), ← neg_sq (y+c)]
    exact pow_le_pow_left₀ (by linarith [hn hzy]) (by linarith) _

theorem rowNorm_le_of_between {n : ℕ} {x y : Fin n → ℝ} {z : ℝ}
    (h : ∀ i, min (y i) z ≤ x i ∧ x i ≤ max (y i) z)
    (hp : ∀ i, z < y i → 0 ≤ z + ((n : ℝ) - 1 - 2*i.val))
    (hn : ∀ i, y i < z → z + ((n : ℝ) - 1 - 2*i.val) ≤ 0) :
    rowNorm x ≤ rowNorm y := by
  apply sum_le_sum
  intro i _
  rw [show x i + n - 1 - 2*i.val = x i + ((n : ℝ) - 1 - 2*i.val) by ring,
    show y i + n - 1 - 2*i.val = y i + ((n : ℝ) - 1 - 2*i.val) by ring]
  exact square_le_of_between _ _ _ _ (h i) (hp i) (hn i)

theorem norm_contained (hr : 3*(p+q) ≤ r) (hs : 3*(p+q) ≤ s)
    {ξ η : UnitaryWeight r s} (hf : Fits p q η) (h : Contained 0 (q-p) ξ η) :
    ξ.cost ≤ η.cost := by
  obtain ⟨hu,hv,hw,hz⟩ := hf
  rw [cost_eq, cost_eq]
  apply add_le_add
  · apply rowNorm_le_of_between (z := 0)
    · intro i
      simpa only [vacuum, entry_top, Int.cast_zero] using h.between (.inl i)
    · intro i hi
      have := hu i hi
      have hl : (2 : ℝ)*i.val + 1 ≤ r := by exact_mod_cast (show 2*i.val + 1 ≤ r by omega)
      linarith
    · intro i hi
      have := hv i hi
      have hl : (r : ℝ) ≤ 2*i.val := by exact_mod_cast (show r ≤ 2*i.val by omega)
      linarith
  · apply rowNorm_le_of_between (z := (q : ℝ) - p)
    · intro j
      simpa only [vacuum, entry_bottom, Int.cast_sub, Int.cast_natCast] using h.between (.inr j)
    · intro j hj
      have := hw j hj
      have hl : (2 : ℝ)*j.val + 1 + p ≤ s + (q : ℝ) := by
        exact_mod_cast (show 2*j.val + 1 + p ≤ s + q by omega)
      linarith
    · intro j hj
      have := hz j hj
      have hl : (s : ℝ) + q ≤ 2*j.val + (p : ℝ) := by
        exact_mod_cast (show s + q ≤ 2*j.val + p by omega)
      linarith

namespace Datum
variable (D : Datum)

/-- The original lowest norm and (14) imply minimality of Φτ among
all images of occurring weights. -/
theorem phi_minimal {a b : ℤ} {S : Finset (Index D.p D.q)} (hc : D.Cut S)
    (hsep : Separates D.τ.val S a b) (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s)
    (hab : (r : ℤ) - s = a - b) (μ : D.Weight) (ho : D.G.Occurs D.X μ) :
    (phi r s a b D.τ.val).cost ≤ (phi r s a b μ.val).cost := by
  have he := norm_phi hr hs hab (D.G.total_eq D.X (μ := μ) (τ := D.τ) D.integral ho D.lowest.1)
  have hn : 0 ≤ (r : ℝ) + s - D.p - D.q := by
    have := (show (D.p : ℝ) + D.q ≤ r + (s : ℝ) by exact_mod_cast
      (show D.p + D.q ≤ r+s by omega))
    linarith
  exact sub_nonneg.mp (he.symm ▸ add_nonneg (sub_nonneg.mpr (D.lowest.2 μ ho))
    (mul_nonneg hn (sub_nonneg.mpr (D.least_degree hc hsep μ ho))))

/-- The norm assertion of Lemma 3.3 for every contribution satisfying
the length and containment conditions of Lemma 3.2. The bound on the
new ranks is uniform over all target types. -/
theorem lifted_norm_le {a b : ℤ} {S : Finset (Index D.p D.q)} (hc : D.Cut S)
    (hsep : Separates D.τ.val S a b) (hr : 3*(D.p+D.q) ≤ r) (hs : 3*(D.p+D.q) ≤ s)
    (hab : (r : ℤ) - s = a - b) (μ : D.Weight) (ho : D.G.Occurs D.X μ)
    (η : UnitaryWeight r s) (hf : Fits D.p D.q η)
    (h : Contained 0 (D.q-D.p) (phi r s a b μ.val) η) :
    (phi r s a b D.τ.val).cost ≤ η.cost :=
  (D.phi_minimal hc hsep (r := r) (s := s) (by omega) (by omega) hab μ ho).trans
    (norm_contained hr hs hf h)

end Datum
end Upq
