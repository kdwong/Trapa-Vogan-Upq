import Upq.OppositionWord
import Upq.SpectralRestriction
import Mathlib.Tactic.Abel

/-! # Root operators preserve the required weight spaces in each exchange -/

noncomputable section
open LinearMap
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {γ : Weight n} {x : L.V}

theorem Rational.adjoint (h : L.Rational) (i j : Fin n) :
    LinearMap.adjoint (L.E i j) = L.E j i := by
  ext v
  apply ext_inner_right ℂ
  intro w
  rw [LinearMap.adjoint_inner_left,h.hermitian]

theorem Rational.shift (h : L.Rational) (i j : Fin n) (hx : x ∈ L.weight γ) :
    L.E i j x ∈ L.weight (γ + box i - box j) := by
  intro k
  have hb := h.bracket k k i j x
  rw [(L.mem_weight γ x).mp hx k,map_smul] at hb
  rw [Pi.sub_apply,Pi.add_apply,box,box,Int.cast_sub,Int.cast_add,sub_smul,add_smul]
  rw [sub_eq_iff_eq_add.mp hb]
  split_ifs <;> subst_vars <;> simp <;> abel

theorem Rational.pair (h : L.Rational) (i j : Fin n) (hx : x ∈ L.weight γ) :
    L.E j i (L.E i j x) ∈ L.weight γ := by
  have hh := h.shift j i (h.shift i j hx)
  rwa [show γ+box i-box j+box j-box i = γ by abel] at hh

theorem Rational.casimir_of_le (h : L.Rational) {i j : Fin n} (hl : γ j ≤ γ i) :
    L.casimir γ i j = L.E j i * L.E i j := by simp [casimir,raise,hl,h.adjoint]

theorem Rational.casimir_of_ge (h : L.Rational) {i j : Fin n} (hl : γ i ≤ γ j)
    (hx : x ∈ L.weight γ) : L.casimir γ i j x = L.E i j (L.E j i x) := by
  rcases hl.eq_or_lt with he|he
  · rw [h.casimir_of_le he.ge,Module.End.mul_apply]
    apply sub_eq_zero.mp
    rw [h.bracket j i i j,hx j,hx i,he]
    simp
  · simp [casimir,raise,he.not_ge,h.adjoint]

theorem Rational.casimir_stable (h : L.Rational) (i j : Fin n)
    (hx : x ∈ L.weight γ) : L.casimir γ i j x ∈ L.weight γ := by
  rcases le_total (γ j) (γ i) with he|he
  · rw [h.casimir_of_le he]
    exact h.pair i j hx
  · rw [h.casimir_of_ge he hx]
    exact h.pair j i hx

theorem Rational.exchange_stable (h : L.Rational) (i j : Fin n) (t : ℝ)
    (hx : x ∈ L.weight γ) : L.exchange γ i j t x ∈ L.weight γ :=
  Hermitian.spectral_subspace (LinearMap.isSymmetric_adjoint_mul_self (L.raise γ i j)) _
    (fun _ h' ↦ h.casimir_stable i j h') hx

end Upq.Angular.Space
