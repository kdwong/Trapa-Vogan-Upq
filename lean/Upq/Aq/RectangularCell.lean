import Upq.Aq.MatrixEuler
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.MvPolynomial.Funext

/-! # The dense triangular orbit of a rectangular matrix -/

noncomputable section
open Matrix Finset
open scoped Classical
namespace Upq.Aq.Rectangular
variable {m n k : ℕ}

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

/-- The rectangular matrix with ones on its main diagonal. -/
def unit (m n : ℕ) : Mat m n :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

private def border (a : ℂ) (c : Fin m → ℂ) (r : Fin n → ℂ) (X : Mat m n) :
    Mat (m+1) (n+1) :=
  Matrix.of (Fin.cons (Fin.cons a r) fun i ↦ Fin.cons (c i) (X i))

private theorem triangular {L : Mat m m} (h : L.IsLowerTriangular)
    (a : ℂ) (c : Fin m → ℂ) : (border a c 0 L).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (lt_irrefl _ hij).elim
  · simp [border]
  · simp at hij
  exact h (Fin.succ_lt_succ_iff.mp hij)

private theorem border_mul (a : ℂ) (ha : a ≠ 0) (c : Fin m → ℂ) (r : Fin n → ℂ)
    (L : Mat m m) (R : Mat n n) :
    border a c 0 L * unit (m+1) (n+1) * (border 1 (fun j ↦ r j/a) 0 R)ᵀ =
      border a c r (L * unit m n * Rᵀ + Matrix.of fun i j ↦ c i * (r j/a)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,unit,border,add_comm]
  field_simp

private theorem continuous_border {T : Type} [TopologicalSpace T]
    {a : T → ℂ} {c : Fin m → ℂ} {r : Fin n → ℂ} {f : T → Mat m n}
    (ha : Continuous a) (hf : Continuous f) :
    Continuous (fun t ↦ border (a t) c r (f t)) := by
  refine continuous_matrix fun i j ↦ ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [border,ha] <;> try exact continuous_const
  exact hf.matrix_elem _ _

theorem dense_orbit (F : Mat m n → ℂ) (hf : Continuous F)
    (hv : ∀ L : Mat m m, L.IsLowerTriangular → ∀ R : Mat n n, R.IsLowerTriangular →
      F (L * unit m n * Rᵀ) = 0) (X : Mat m n) : F X = 0 := by
  induction m generalizing n with
  | zero =>
    exact (congrArg F (Subsingleton.elim X _)).trans
      (hv 0 (by intro i; exact Fin.elim0 i) 0 (by intro i j h; rfl))
  | succ m ih =>
    cases n with
    | zero =>
      exact (congrArg F (Subsingleton.elim X _)).trans
        (hv 0 (by intro i j h; rfl) 0 (by intro i; exact Fin.elim0 i))
    | succ n =>
      let c := fun i : Fin m ↦ X i.succ 0
      let r := fun j : Fin n ↦ X 0 j.succ
      let W := X.submatrix Fin.succ Fin.succ
      have he : X = border (X 0 0) c r W := by
        ext i j
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp [border,W,c,r]
      have hz : (fun a ↦ F (border a c r W)) = fun _ ↦ 0 := by
        refine Continuous.ext_on (dense_compl_singleton (0 : ℂ))
          (hf.comp (continuous_border continuous_id continuous_const)) continuous_const ?_
        intro a ha
        let D : Mat m n := Matrix.of fun i j ↦ c i * (r j/a)
        have h := ih (fun T ↦ F (border a c r (T+D)))
          (hf.comp (continuous_border continuous_const (continuous_id.add continuous_const)))
          (fun L hL R hR ↦ ?_) (W-D)
        · rwa [sub_add_cancel] at h
        rw [← border_mul a ha]
        exact hv _ (triangular hL _ _) _ (triangular hR _ _)
      exact (congrArg F he).trans (congrFun hz _)

end Upq.Aq.Rectangular
end
