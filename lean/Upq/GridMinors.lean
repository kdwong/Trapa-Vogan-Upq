import Upq.GridLowest
import Upq.Aq.RectangularCauchy

/-! # Infinitesimal action on products of leading minors -/

noncomputable section
open MvPolynomial Finset
namespace Upq.Oscillator.Grid
open Upq.Aq.Two Upq.Aq.Rectangular
open scoped Matrix
variable {m n : ℕ} {σ : Type}
open Classical

private theorem along (D : FieldOp σ) (x : σ → ℂ) (f : MvPolynomial σ ℂ) :
    HasDerivAt (fun a : ℂ ↦ eval (fun u ↦ x u + a * eval x (D (X u))) f)
      (eval x (D f)) 0 := by
  let r := fun (a : ℂ) u ↦ x u + a * eval x (D (X u))
  have hx (u : σ) : HasDerivAt (fun a ↦ eval (r a) (X u)) (eval x (D (X u))) 0 := by
    simp only [eval_X,r]
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (eval x (D (X u)))).const_add (x u)
  change HasDerivAt (fun a ↦ eval (r a) f) (eval x (D f)) 0
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : D (C c) = 0 := D.map_algebraMap c
    simp only [hc,eval_C,map_zero]
    exact hasDerivAt_const _ _
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add]
    have hr : r 0 = x := by funext j; simp [r]
    convert! hf.mul (hx i) using 1
    rw [hr]
    ring

private def shear (i j : Fin n) (c : ℂ) : Mat n n :=
  1 + Matrix.single j i c

private theorem shear_lower {i j : Fin n} (h : i ≤ j) (c : ℂ) :
    (shear i j c).IsLowerTriangular := by
  intro u v h'
  change u < v at h'
  have e : ¬ (j = u ∧ i = v) := by rintro ⟨rfl,rfl⟩; exact h'.not_ge h
  simp [shear,h'.ne,e]

private theorem shear_weight (t : Sequence) (i j : Fin n) (a c : ℂ) :
    diagonalWeight t (shear i j (a*c)) =
      (1+a*(if i = j then c else 0))^(t j).toNat := by
  rw [diagonalWeight,prod_eq_single j]
  · split <;> simp_all [shear]
  · intro k _ hk
    simp [shear,Ne.symm hk]
  · simp

theorem column_of_highest (z : Fin m × Fin n → σ) (t : Part m n)
    (f : highest m n t.f t.f) (D : FieldOp σ) (i j : Fin n) (c : ℂ)
    (h : i ≤ j) (hd : ∀ u v, D (X (z (u,v))) = if v = j then c • X (z (u,i)) else 0) :
    D (rename z f.val) = (if i = j then c * (t.f j : ℂ) else 0) • rename z f.val := by
  apply MvPolynomial.funext
  intro x
  have e (a : ℂ) :
      eval (fun u ↦ x u + a * eval x (D (X u))) (rename z f.val) =
        (1+a*(if i = j then c else 0))^(t.f j).toNat * eval x (rename z f.val) := by
    let M : Mat m n := Matrix.of fun u v ↦ x (z (u,v))
    have h1 : (1 : Mat m m).IsLowerTriangular := by
      intro u v h'
      exact Matrix.one_apply_ne (show u < v from h').ne
    have H := f.property 1 h1 _ (shear_lower h (a*c)) M
    rw [Matrix.one_mul,show diagonalWeight t.f (1 : Mat m m) = 1 by simp [diagonalWeight],
      one_mul,shear_weight] at H
    rw [eval_rename,eval_rename]
    refine Eq.trans ?_ H
    unfold ev
    congr 2
    funext ⟨u,v⟩
    rw [Function.comp_apply,hd,shear,Matrix.transpose_add,Matrix.transpose_one,
      Matrix.transpose_single,Matrix.mul_add,Matrix.mul_one,Matrix.add_apply]
    by_cases hv : v = j
    · subst v
      rw [if_pos rfl,smul_eq_C_mul,map_mul,eval_C,eval_X,Matrix.mul_single_apply_same]
      simp only [M,Matrix.of_apply]
      ring
    · simp [hv,Matrix.mul_single_apply_of_ne _ _ _ _ _ hv,M]
  have hh := along D x (rename z f.val)
  simp only [e] at hh
  have ha := ((((hasDerivAt_id' (0 : ℂ)).mul_const (if i = j then c else 0)).const_add 1).pow
    (t.f j).toNat).mul_const (eval x (rename z f.val))
  rw [smul_eq_C_mul,map_mul,eval_C,hh.unique ha]
  have hw : ((t.f j).toNat : ℂ) = t.f j := by exact_mod_cast Int.toNat_of_nonneg (t.nonneg j)
  split <;> simp_all [mul_comm]


theorem vanishes_on_block (z : Fin m × Fin n → σ) (f : Upq.Aq.Rectangular.Poly m n)
    (D : FieldOp σ) (h : ∀ u v, D (X (z (u,v))) = 0) : D (rename z f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [rename_C]; exact D.map_algebraMap c
  | add f g hf hg => rw [map_add,map_add,hf,hg,zero_add]
  | mul_X f i hf =>
    obtain ⟨u,v⟩ := i
    rw [map_mul,rename_X,Derivation.leibniz,h,hf,smul_zero,smul_zero,add_zero]

theorem minors (z : Fin m × Fin n → σ) (hz : Function.Injective z)
    (t : Part m n) :
    ∃ f : MvPolynomial σ ℂ, f ≠ 0 ∧
      (∀ D : FieldOp σ, (∀ u v, D (X (z (u,v))) = 0) → D f = 0) ∧
      (∀ (D : FieldOp σ) (i j : Fin n), i ≤ j →
        (∀ u v, D (X (z (u,v))) = if v = j then X (z (u,i)) else 0) →
        D f = (if i = j then (t.f j : ℂ) else 0) • f) := by
  obtain ⟨f,hf⟩ := highest_exists t
  refine ⟨rename z f.val,?_,fun D ↦ vanishes_on_block z f.val D,?_⟩
  · intro e
    have hn : f = 0 := Subtype.ext ((rename_injective _ hz) (e.trans (map_zero _).symm))
    rw [hn,map_zero] at hf
    exact zero_ne_one hf
  intro D i j hij hd
  simpa using column_of_highest z t f D i j 1 hij (by simpa using hd)

end Upq.Oscillator.Grid
end
