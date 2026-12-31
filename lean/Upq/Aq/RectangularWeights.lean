import Upq.Aq.RectangularCell

/-! # Joint highest weights on a matrix space -/

noncomputable section
open Matrix Finset
open scoped Classical
namespace Upq.Aq.Two
variable {m n : ℕ}

abbrev Sequence := ℕ → ℤ

@[ext] structure Part (n m : ℕ) where
  f : Sequence
  nonneg : ∀ i, 0 ≤ f i
  dec : Antitone f
  pad : ∀ i, n ≤ i ∨ m ≤ i → f i = 0

theorem Part.eq_of_values {u v : Part n m} (h : ∀ i : Fin n, u.f i = v.f i) : u = v := by
  refine Part.ext (funext fun i ↦ ?_)
  by_cases hi : i < n
  · exact h ⟨i,hi⟩
  rw [u.pad i (.inl (le_of_not_gt hi)),v.pad i (.inl (le_of_not_gt hi))]

end Upq.Aq.Two

namespace Upq.Aq.Rectangular
open Two
variable {m n : ℕ}

abbrev Poly (m n : ℕ) := MvPolynomial (Fin m × Fin n) ℂ

def ev (X : Mat m n) : Poly m n →+* ℂ :=
  MvPolynomial.eval fun p ↦ X p.1 p.2

def diagonalWeight (u : Sequence) (L : Mat m m) := ∏ i, L i i ^ (u i).toNat

/-- The joint highest weight space for the two polynomial factors.
Writing a generator as a matrix entry, the two upper triangular actions
on generators are substitution by a lower triangular matrix on each index. -/
def highest (m n : ℕ) (u v : Sequence) : Submodule ℂ (Poly m n) where
  carrier := {f | ∀ L : Mat m m, L.IsLowerTriangular → ∀ R : Mat n n, R.IsLowerTriangular →
    ∀ X : Mat m n, ev (L * X * Rᵀ) f = diagonalWeight u L * diagonalWeight v R * ev X f}
  zero_mem' := by intro L hL R hR X; simp
  add_mem' := by
    intro f g hf hg L hL R hR X
    rw [map_add,map_add,hf L hL R hR,hg L hL R hR,mul_add]
  smul_mem' := by
    intro c f hf L hL R hR X
    rw [MvPolynomial.smul_eq_C_mul,map_mul,map_mul,hf L hL R hR]
    simp only [ev,MvPolynomial.eval_C]
    ring

def atUnit (m n : ℕ) (u v : Sequence) : highest m n u v →ₗ[ℂ] ℂ where
  toFun f := ev (unit m n) f.val
  map_add' := by intros; exact map_add _ _ _
  map_smul' c f := by simp [ev,MvPolynomial.smul_eq_C_mul]

theorem atUnit_injective (m n : ℕ) (u v : Sequence) :
    Function.Injective (atUnit m n u v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  change ev (unit m n) f.val = 0 at h
  have hc : Continuous fun X : Mat m n ↦ ev X f.val :=
    (MvPolynomial.continuous_eval f.val).comp (continuous_pi fun t ↦ continuous_id.matrix_elem t.1 t.2)
  have hz := dense_orbit _ hc (fun L hL R hR ↦ by rw [f.property L hL R hR,h,mul_zero])
  refine Subtype.ext (MvPolynomial.funext fun x ↦ ?_)
  exact (hz (Matrix.of fun i j ↦ x (i,j))).trans (map_zero _).symm

private def dilation (m k : ℕ) : Mat m m :=
  diagonal fun i ↦ if i.val = k then 2 else 1

private theorem dilation_lower (m k : ℕ) : (dilation m k).IsLowerTriangular := by
  intro i j h
  exact diagonal_apply_ne _ (show i < j from h).ne

private theorem weight_dilation (u : Part m m) (k : ℕ) :
    diagonalWeight u.f (dilation m k) = (2:ℂ)^(u.f k).toNat := by
  by_cases hk : k < m
  · rw [diagonalWeight,prod_eq_single (⟨k,hk⟩ : Fin m)]
    · simp [dilation]
    · intro j _ hj
      simp [dilation,show j.val ≠ k from fun he ↦ hj (Fin.ext he)]
    · simp
  · rw [u.pad k (.inl (le_of_not_gt hk))]
    simp only [diagonalWeight,Int.toNat_zero,pow_zero]
    exact prod_eq_one fun i _ ↦ by simp [dilation,show i.val ≠ k by omega]

theorem matching (u : Part m m) (v : Part n n)
    (f : highest m n u.f v.f) (hf : f ≠ 0) : u.f = v.f := by
  have hn : ev (unit m n) f.val ≠ 0 := fun h ↦
    hf (atUnit_injective m n u.f v.f (h.trans (map_zero (atUnit m n u.f v.f)).symm))
  funext k
  have he : dilation m k * unit m n = unit m n * (dilation n k)ᵀ := by
    ext i j
    by_cases h : i.val = j.val <;> simp [dilation,unit,diagonal_mul,mul_diagonal,h]
  have h1 : ∀ t : ℕ, (1 : Mat t t).IsLowerTriangular := by
    intro t i j hij
    exact Matrix.one_apply_ne (show i < j from hij).ne
  have ha := f.property _ (dilation_lower m k) _ (h1 n) (unit m n)
  have hb := f.property _ (h1 m) _ (dilation_lower n k) (unit m n)
  have ho (t : ℕ) (w : Sequence) : diagonalWeight w (1 : Mat t t) = 1 := by
    simp [diagonalWeight]
  rw [transpose_one,Matrix.mul_one,he,ho,mul_one,weight_dilation] at ha
  rw [Matrix.one_mul,ho,one_mul,weight_dilation] at hb
  have hx : (2:ℕ)^(u.f k).toNat = (2:ℕ)^(v.f k).toNat := by
    exact_mod_cast mul_right_cancel₀ hn (ha.symm.trans hb)
  have := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective hx
  have := u.nonneg k
  have := v.nonneg k
  omega

end Upq.Aq.Rectangular
end
