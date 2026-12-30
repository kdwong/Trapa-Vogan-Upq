import Upq.RootString

/-! # The Casimir eigenvalues at a specified weight -/

noncomputable section
namespace Upq.Angular.Space
open Module
variable {n : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V} {z : ℂ}

theorem Rational.eigen_power (h : L.Rational) (hij : i ≠ j) (hx : x ∈ L.weight γ)
    (hz : L.E j i (L.E i j x) = z • x) (k : ℕ) :
    L.E j i (L.E i j ((L.E i j ^ k) x)) =
      (z - k * ((γ i : ℂ) - γ j + k + 1)) • ((L.E i j ^ k) x) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hb := h.bracket j i i j ((L.E i j ^ (k+1)) x)
    obtain ⟨hi,hj⟩ := h.root_power hij hx (k+1)
    rw [if_pos rfl,if_pos rfl,hj,hi,← sub_smul] at hb
    rw [sub_eq_iff_eq_add.mp hb,pow_succ',End.mul_apply,ih,map_smul,← add_smul]
    push_cast
    congr 1
    ring

theorem Rational.eigen_level (h : L.Rational) (hij : i ≠ j) (ha : γ j ≤ γ i)
    (hx : x ∈ L.weight γ) (hx0 : x ≠ 0) (hz : L.E j i (L.E i j x) = z • x) :
    ∃ l : ℕ, z = (level (diff γ i j) l : ℂ) := by
  obtain ⟨l,hl,he⟩ := h.string_end hij hx hx0
  have ht := h.eigen_power hij hx hz l
  rw [he,map_zero] at ht
  have eq := sub_eq_zero.mp ((smul_eq_zero.mp ht.symm).resolve_right hl)
  have hd : (diff γ i j : ℂ) = (γ i : ℂ) - γ j := by
    rw [← Int.cast_sub,← Int.natAbs_of_nonneg (sub_nonneg.mpr ha),Int.cast_natCast]
    rfl
  refine ⟨l,?_⟩
  rw [eq,level,Nat.cast_mul,Nat.cast_add,Nat.cast_add,hd,Nat.cast_one]

theorem Rational.casimir_level (h : L.Rational) (hij : i ≠ j)
    (hx : x ∈ L.weight γ) (hx0 : x ≠ 0) (hz : L.casimir γ i j x = z • x) :
    ∃ l : ℕ, z = (level (diff γ i j) l : ℂ) := by
  rcases le_total (γ j) (γ i) with ha|ha
  · rw [h.casimir_of_le ha,End.mul_apply] at hz
    exact h.eigen_level hij ha hx hx0 hz
  · rw [h.casimir_of_ge ha hx] at hz
    have hd : diff γ i j = diff γ j i := by
      unfold diff
      rw [← neg_sub (γ i) (γ j),Int.natAbs_neg]
    rw [hd]
    exact h.eigen_level hij.symm ha hx hx0 hz

end Upq.Angular.Space
