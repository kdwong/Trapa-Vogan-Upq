import Upq.RealPair
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # An orthonormal basis for two commuting Hermitian operators -/

noncomputable section
open LinearMap Module.End
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def UnitLine (A B : Module.End ℂ V) (x : V) :=
  ‖x‖ = 1 ∧ A x = (square A x : ℂ) • x ∧ B x = (square B x : ℂ) • x

omit [FiniteDimensional ℂ V] in
theorem eigen_square {A : Module.End ℂ V} {x : V} {a : ℂ} (h : A.IsSymmetric)
    (hx : ‖x‖ = 1) (ha : A x = a • x) : A x = (square A x : ℂ) • x := by
  have e := h x x
  rw [ha,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hx] at e
  simp only [map_one,one_pow,mul_one] at e
  rw [square,pairRe,ha,inner_smul_left,inner_self_eq_norm_sq_to_K,hx]
  simp only [map_one,one_pow,mul_one,Complex.conj_re]
  rw [Complex.conj_eq_iff_re.mp e]

theorem joint_basis {A B : Module.End ℂ V} (ha : A.IsSymmetric)
    (hb : B.IsSymmetric) (hc : Commute A B) :
    ∃ (ι : Type) (_ : Fintype ι) (e : OrthonormalBasis ι ℂ V),
      ∀ i, UnitLine A B (e i) := by
  classical
  let U (a : A.Eigenvalues) := A.eigenspace a
  have inv (a : A.Eigenvalues) : ∀ v ∈ U a, B v ∈ U a := by
    intro v hv
    unfold U at *
    rw [mem_eigenspace_iff]
    rw [← mul_apply,hc.eq,mul_apply,mem_eigenspace_iff.mp hv,map_smul]
  let e (a : A.Eigenvalues) := (hb.restrict_invariant (inv a)).eigenvectorBasis rfl
  let f := ha.direct_sum_isInternal.collectedOrthonormalBasis ha.orthogonalFamily_eigenspaces' e
  refine ⟨_,_,f,fun i ↦ ⟨f.orthonormal.1 i,?_,?_⟩⟩
  · apply eigen_square ha (f.orthonormal.1 i) (a := i.1)
    exact mem_eigenspace_iff.mp (ha.direct_sum_isInternal.collectedOrthonormalBasis_mem
      ha.orthogonalFamily_eigenspaces' e i)
  · have eq : f i = (e i.1 i.2 : V) := by
      simp [f,DirectSum.IsInternal.collectedOrthonormalBasis]
    apply eigen_square hb (f.orthonormal.1 i)
      (a := ((hb.restrict_invariant (inv i.1)).eigenvalues rfl i.2 : ℂ))
    rw [eq]
    exact congrArg (Submodule.subtype (U i.1))
      ((hb.restrict_invariant (inv i.1)).apply_eigenvectorBasis rfl i.2)

end Upq.Hermitian
