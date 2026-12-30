import Upq.LowerMultiplicity
import Upq.CyclicFactor
import ClassicalFPP.FiniteHermitianAdjoint
import ClassicalFPP.HermitianMultiplicityTracePositive

/-! # The trace form in Section 5.2 and full isotypic nonnegativity -/

noncomputable section
namespace Upq
open Angular Upq.Compact ClassicalFPP
variable {p n : ℕ} {L : Space n} {δ : Angular.Weight n}
    {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The standard positive reference form on the source of the multiplicity maps. -/
theorem Angular.Space.inner_positive (L : Space n) (x : L.V) (hx : x ≠ 0) :
    0 < (innerₛₗ ℂ x x).re := (re_inner_self_pos (𝕜 := ℂ)).mpr hx

theorem Angular.Space.inner_nondegenerate (L : Space n) :
    (innerₛₗ ℂ : Sesqui L.V).Nondegenerate :=
  nondegenerate_of_diagonal_positive _ L.inner_positive

theorem Angular.Space.inner_symm (L : Space n) : (innerₛₗ ℂ : Sesqui L.V).IsSymm :=
  ⟨fun x y ↦ inner_conj_symm y x⟩

/-- The FPP Hermitian multiplicity trace with the given inner product on L. -/
def tracePair (L : Space n) (H : Sesqui V) : Sesqui (L.V →ₗ[ℂ] V) :=
  hermitianMultiplicityTraceForm (innerₛₗ ℂ) L.inner_nondegenerate.2 H LinearMap.id
    (exists_finiteHermitianAdjoint _ L.inner_nondegenerate.2 H)

theorem tracePair_apply (L : Space n) (H : Sesqui V) (S T : L.V →ₗ[ℂ] V) :
    tracePair L H S T = ∑ i, H (S (stdOrthonormalBasis ℂ L.V i)) (T (stdOrthonormalBasis ℂ L.V i)) := by
  obtain ⟨a,ha⟩ := exists_finiteHermitianAdjoint _ L.inner_nondegenerate.2 H S
  rw [tracePair,hermitianMultiplicityTraceForm_eq_trace _ _ _ _ _ _ _ a ha,
    LinearMap.trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ L.V).toBasis]
  simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,LinearMap.comp_apply,
    LinearMap.id_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ ha _ _

theorem tracePair_symm (L : Space n) {H : Sesqui V} (h : H.IsSymm) : (tracePair L H).IsSymm :=
  hermitianMultiplicityTraceForm_symm _ _ _ _ _ L.inner_symm L.inner_nondegenerate.1 h

theorem tracePair_positive (L : Space n) {H : Sesqui V} (h : ∀ x ≠ 0, 0 < (H x x).re)
    {S : L.V →ₗ[ℂ] V} (hs : S ≠ 0) : 0 < (tracePair L H S S).re :=
  hermitianMultiplicityTraceForm_positive_of_nonzero _ _ _ LinearMap.id _ L.inner_symm
    L.inner_positive h S hs

theorem tracePair_zero (L : Space n) {H : Sesqui V} (h : ∀ x ≠ 0, 0 < (H x x).re)
    {S : L.V →ₗ[ℂ] V} (hs : tracePair L H S S = 0) : S = 0 :=
  Classical.byContradiction fun hn ↦ (tracePair_positive L h hn).ne' (congrArg Complex.re hs)

open LinearMap in
theorem Angular.Space.Rational.adjoint_equiv {M : Space n} (hl : L.Rational) (hm : M.Rational)
    {f : L.V →ₗ[ℂ] M.V} (hf : ∀ i j u, M.E i j (f u) = f (L.E i j u))
    (i j) (v : M.V) : L.E i j (LinearMap.adjoint f v) = LinearMap.adjoint f (M.E i j v) := by
  apply ext_inner_right ℂ
  intro w
  rw [hl.hermitian,adjoint_inner_left,adjoint_inner_left,hm.hermitian,hf]

open scoped InnerProductSpace in
/-- The Riesz map for an invariant pairing on two compact test spaces
intertwines their infinitesimal actions. -/
theorem Angular.Space.Rational.riesz_intertwiner {M : Space n} (hl : L.Rational)
    (H : Sesqui V) (S : L.V →ₗ[ℂ] V) (T : M.V →ₗ[ℂ] V)
    (h : ∀ i j u v, H (T u) (S (L.E j i v)) = H (T (M.E i j u)) (S v)) :
    ∃ f ∈ M.intertwiners L.E, ∀ u v, ⟪f u,v⟫_ℂ = H (T u) (S v) := by
  let b := (H.comp T).compl₂ S
  have he (u v) : ⟪sesquilinearRiesz b u,v⟫_ℂ = H (T u) (S v) := sesquilinearRiesz_eval b u v
  refine ⟨_,?_,he⟩
  rintro ⟨i,j⟩ u
  apply ext_inner_right ℂ
  intro v
  rw [hl.hermitian,he,he,h]

def TraceNonnegative (L : Space n) (E : Compact.Action p n V) (H : Sesqui V) : Prop :=
  ∀ T, LowerMap L E T → 0 ≤ (tracePair L H T T).re

theorem trace_neg (h : L.Simple δ) (H : Sesqui V) (T : L.V →ₗ[ℂ] V)
    (hi : Function.Injective T) (hneg : ∀ v, T v ≠ 0 → (H (T v) (T v)).re < 0) :
    (tracePair L H T T).re < 0 := by
  obtain ⟨x,_,hne,_⟩ := h.highest
  have hn : 0 < Module.finrank ℂ L.V := Module.finrank_pos_iff.mpr ⟨x,0,hne⟩
  rw [tracePair_apply,Complex.re_sum]
  apply Finset.sum_neg _ ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  intro i _
  apply hneg
  simpa only [map_zero] using hi.ne ((stdOrthonormalBasis ℂ L.V).orthonormal.ne_zero i)

namespace UnitaryPair
variable (G : UnitaryPair p n) (X : Representations.{0} G.pair) (hc : X.IsHarishChandra)
  (H : G.Form X)
include hc

theorem trace_iff (hl : L.Simple δ) :
    TraceNonnegative L (G.units X) H.toForm ↔
    G.NonnegativeAt X H (dominantLower p hl.dominant) := by
  let μ := dominantLower p hl.dominant
  constructor
  · intro ht v hv
    by_contra! hneg
    obtain ⟨N,⟨hst,hn⟩,hne,hN⟩ := G.negative_subspace X hc H (μ := μ) ⟨v,hv,hneg⟩
    obtain ⟨x,hx,hw,hx0⟩ := (G.resolution X hc).highest_in μ N hst hn hne
    obtain ⟨T,hT,hi,hsT⟩ := External.lowerCopy (G.rational X hc) hl N hst hx hw hx0
    exact (ht T hT).not_gt (trace_neg hl H.toForm T hi fun w ↦ hN _ (hsT w))
  · intro h T hT
    rw [tracePair_apply,Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    apply h
    rw [G.space_eq X hc]
    exact hT.isotype hl _

end UnitaryPair
end Upq
