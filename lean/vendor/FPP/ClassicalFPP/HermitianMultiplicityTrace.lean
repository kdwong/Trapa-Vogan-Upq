import ClassicalFPP.AdjointTrace

noncomputable section

open scoped ComplexConjugate

namespace ClassicalFPP

variable {V W M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]

/-- Strict positivity on the diagonal implies both separating properties. -/
theorem nondegenerate_of_diagonal_positive (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hpos : ∀ v, v ≠ 0 → 0 < (H v v).re) : H.Nondegenerate := by
  constructor <;> intro v hv <;> by_contra hne <;>
    have h := hpos v hne <;> simp only [hv v, Complex.zero_re, lt_self_iff_false] at h

/-- The adjoint for a right-separating reference form is unique. -/
theorem hermitianMultiplicityAdjoint_unique (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : H.SeparatingRight) (K : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (F : V →ₗ[ℂ] W) (A B : W →ₗ[ℂ] V)
    (hA : ∀ v w, H v (A w) = K (F v) w)
    (hB : ∀ v w, H v (B w) = K (F v) w) : A = B := by
  ext w
  apply sub_eq_zero.mp
  apply hH
  intro v
  simp only [map_sub, hA, hB, sub_self]

variable (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : H.SeparatingRight)
  (K : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (F : M →ₗ[ℂ] (V →ₗ[ℂ] W))
  (hAdj : ∀ m, ∃ A : W →ₗ[ℂ] V, ∀ v w, H v (A w) = K (F m v) w)

/-- Adjoint formation is conjugate linear in the multiplicity. -/
def hermitianMultiplicityAdjoint : M →ₗ⋆[ℂ] (W →ₗ[ℂ] V) where
  toFun m := (hAdj m).choose
  map_add' m n := by
    apply hermitianMultiplicityAdjoint_unique H hH K (F (m + n))
      _ _ (hAdj (m + n)).choose_spec
    intro v w
    simp only [LinearMap.add_apply, map_add, (hAdj m).choose_spec, (hAdj n).choose_spec]
  map_smul' c m := by
    apply hermitianMultiplicityAdjoint_unique H hH K (F (c • m))
      _ _ (hAdj (c • m)).choose_spec
    intro v w
    simp only [LinearMap.smul_apply, map_smul, map_smulₛₗ,
      (hAdj m).choose_spec]

theorem hermitianMultiplicityAdjoint_spec (m : M) (v : V) (w : W) :
    H v (hermitianMultiplicityAdjoint H hH K F hAdj m w) = K (F m v) w :=
  (hAdj m).choose_spec v w

/-- The trace form on multiplicities, using the given reference and coefficient forms. -/
def hermitianMultiplicityTraceForm : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ :=
  (((LinearMap.llcomp ℂ V W V).compr₂ (LinearMap.trace ℂ V)).comp
    (hermitianMultiplicityAdjoint H hH K F hAdj)).compl₂ F

theorem hermitianMultiplicityTraceForm_apply (m n : M) :
    hermitianMultiplicityTraceForm H hH K F hAdj m n =
      LinearMap.trace ℂ V ((hermitianMultiplicityAdjoint H hH K F hAdj m).comp (F n)) :=
  rfl

/-- Any adjoint satisfying the original identity computes the same trace form. -/
theorem hermitianMultiplicityTraceForm_eq_trace (m n : M) (A : W →ₗ[ℂ] V)
    (hA : ∀ v w, H v (A w) = K (F m v) w) :
    hermitianMultiplicityTraceForm H hH K F hAdj m n =
      LinearMap.trace ℂ V (A.comp (F n)) := by
  rw [hermitianMultiplicityTraceForm_apply,
    hermitianMultiplicityAdjoint_unique H hH K (F m) _ A
      (hermitianMultiplicityAdjoint_spec H hH K F hAdj m) hA]

variable [FiniteDimensional ℂ V]

/-- Hermitian reference and coefficient forms induce a Hermitian multiplicity form;
the coefficient form need not be nondegenerate or positive. -/
theorem hermitianMultiplicityTraceForm_symm (hsH : H.IsSymm) (hlH : H.SeparatingLeft)
    (hsK : K.IsSymm) : (hermitianMultiplicityTraceForm H hH K F hAdj).IsSymm := by
  constructor
  intro m n
  apply (trace_eq_conj_of_adjoint H hlH
    ((hermitianMultiplicityAdjoint H hH K F hAdj m).comp (F n))
    ((hermitianMultiplicityAdjoint H hH K F hAdj n).comp (F m)) ?_).symm
  intro x y
  calc
    H (hermitianMultiplicityAdjoint H hH K F hAdj m (F n x)) y =
        conj (H y (hermitianMultiplicityAdjoint H hH K F hAdj m (F n x))) :=
      (hsH.eq y _).symm
    _ = conj (K (F m y) (F n x)) := by
      rw [hermitianMultiplicityAdjoint_spec]
    _ = K (F n x) (F m y) := hsK.eq _ _
    _ = H x (hermitianMultiplicityAdjoint H hH K F hAdj n (F m y)) :=
      (hermitianMultiplicityAdjoint_spec H hH K F hAdj n x (F m y)).symm

end ClassicalFPP

