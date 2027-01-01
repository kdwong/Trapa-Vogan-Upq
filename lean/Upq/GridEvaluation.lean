import Upq.GridTaylor

/-! # A polynomial eigenvector is determined at a point with spanning tangent vectors -/

noncomputable section
open MvPolynomial Finset Submodule
namespace Upq.Oscillator.Grid
variable {σ : Type}
open Classical

def Affine (D : FieldOp σ) : Prop := ∀ i j, ∃ c : ℂ, pderiv i (D (X j)) = c • (1 : MvPolynomial σ ℂ)

theorem Affine.partial (u : σ) : Affine (pderiv u) := by
  intro i j
  refine ⟨0,?_⟩
  by_cases h : j = u <;> simp [h]

variable [Fintype σ]

theorem Affine.commutator {D : FieldOp σ} (h : Affine D) (i : σ) :
    ∃ c : σ → ℂ, ⁅(pderiv i : FieldOp σ),D⁆ = ∑ j, c j • (pderiv j : FieldOp σ) := by
  choose c hc using h i
  refine ⟨c,derivation_ext fun k ↦ ?_⟩
  rw [Derivation.commutator_apply,hc,fields_sum,sum_eq_single k]
  · simp only [Derivation.smul_apply,pderiv_X_self]
    by_cases he : k = i
    · subst k
      simp
    · rw [pderiv_X_of_ne he,map_zero,sub_zero]
  · intro j _ hj
    rw [Derivation.smul_apply,pderiv_X_of_ne (Ne.symm hj),smul_zero]
  · simp

/-- At a, the affine vector fields for which f is an eigenvector
span the tangent space. The eigenvalues need not be distinct. -/
def RegularAt (a : σ → ℂ) (f : MvPolynomial σ ℂ) : Prop :=
  ∀ g : MvPolynomial σ ℂ,
    (∀ D : FieldOp σ, Affine D → (∃ c : ℂ, D f = c • f) → eval a (D g) = 0) →
      ∀ i, eval a (pderiv i g) = 0

variable {a : σ → ℂ} {f : MvPolynomial σ ℂ}

theorem RegularAt.higher (h : RegularAt a f) (n : ℕ) (g : MvPolynomial σ ℂ)
    (hg : g ∈ vanishAt a n)
    (hd : ∀ D : FieldOp σ, Affine D → (∃ c : ℂ, D f = c • f) → D g ∈ vanishAt a n) :
    g ∈ vanishAt a (n+1) := by
  induction n generalizing g with
  | zero =>
    rw [vanish_succ]
    exact fun i ↦ vanish_zero.mpr (h g (fun D ha he ↦ vanish_zero.mp (hd D ha he)) i)
  | succ n ih =>
    rw [vanish_succ]
    intro i
    refine ih _ (vanish_succ.mp hg i) ?_
    intro D ha he
    obtain ⟨c,hc⟩ := ha.commutator i
    have e : D (pderiv i g) = pderiv i (D g) - ∑ j, c j • pderiv j g := by
      rw [eq_sub_iff_add_eq]
      symm
      rw [← sub_eq_iff_eq_add',← Derivation.commutator_apply,hc,fields_sum]
      simp only [Derivation.smul_apply]
    rw [e]
    exact (vanishAt a n).sub_mem (vanish_succ.mp (hd D ha he) i)
      (sum_mem fun j _ ↦ (vanishAt a n).smul_mem _ (vanish_succ.mp hg j))

theorem RegularAt.nonzero (h : RegularAt a f) (hf : f ≠ 0) : eval a f ≠ 0 := by
  intro he
  apply hf
  apply vanishing_orders a
  intro n
  induction n with
  | zero => exact vanish_zero.mpr he
  | succ n ih =>
    apply h.higher n f ih
    rintro D _ ⟨c,hc⟩
    rw [hc]
    exact (vanishAt a n).smul_mem c ih

end Upq.Oscillator.Grid
end
