import ClassicalFPP.ComplexCoordinateConjugation
import ClassicalFPP.CompactOrthogonality
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section

open Representation WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct
open scoped ComplexConjugate MonoidAlgebra InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

namespace RationalComodule

def regularTranslation {B : Type*} [CommRing B] [HopfAlgebra ℂ B] (p : B →ₐ[ℂ] ℂ) : B →ₐ[ℂ] B :=
  (Algebra.TensorProduct.lift (AlgHom.id ℂ B) ((Algebra.ofId ℂ B).comp p)
    (fun _ _ ↦ mul_comm _ _)).comp (Bialgebra.comulAlgHom ℂ B)

theorem regularTranslation_apply {B : Type*} [CommRing B] [HopfAlgebra ℂ B] (p : B →ₐ[ℂ] ℂ) (a : B) :
    regularTranslation p a = atPoint p (inferInstance : TauCeti.Comodule ℂ B B) a := by
  change Algebra.TensorProduct.lift (AlgHom.id ℂ B) ((Algebra.ofId ℂ B).comp p)
      (fun _ _ ↦ mul_comm _ _) (Coalgebra.comul a) =
    LinearMap.tensorComponent p.toLinearMap (Coalgebra.comul a)
  generalize Coalgebra.comul (R := ℂ) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [LinearMap.tensorComponent_tmul, Algebra.smul_def, mul_comm]

/-- Composition of two algebraic evaluations is the corresponding
evaluation after right translation on the regular comodule. -/
theorem regular_eval_atPoint {A : Type*} [CommRing A] [HopfAlgebra ℂ A]
    (p q : A →ₐ[ℂ] ℂ) (a : A) :
    p (atPoint q (inferInstance : TauCeti.Comodule ℂ A A) a) =
      ((toConv p) * (toConv q)).ofConv a := by
  rw [AlgHom.convMul_apply]
  change p (LinearMap.tensorComponent q.toLinearMap (Coalgebra.comul a)) = _
  generalize Coalgebra.comul (R := ℂ) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [LinearMap.tensorComponent_tmul, smul_eq_mul, mul_comm]

theorem regular_eval_atPoint_mul {K A : Type*} [Group K] [CommRing A] [HopfAlgebra ℂ A]
    (s : K →* WithConv (A →ₐ[ℂ] ℂ)) (k l : K) (a : A) :
    (s k).ofConv (atPoint (s l).ofConv (inferInstance : TauCeti.Comodule ℂ A A) a) =
      (s (k * l)).ofConv a := by
  rw [regular_eval_atPoint, map_mul]

end RationalComodule

section Functional

variable {K B : Type*} [Group K] [CommRing B] [HopfAlgebra ℂ B]
  (γ : CoordinateConjugation B) (ρ : Representation ℂ K B)

/-- A semisimple action on regular functions has a normalized invariant
functional that commutes with the real-form conjugation. -/
theorem exists_normalized_real_coordinate_functional
    [Nontrivial B] [IsSemisimpleRepresentation ρ]
    (hone : ∀ k, ρ k 1 = 1)
    (hconj : ∀ k a, ρ k (γ.equiv a) = γ.equiv (ρ k a)) :
    ∃ Λ : B →ₗ[ℂ] ℂ, Λ 1 = 1 ∧
      (∀ k a, Λ (ρ k a) = Λ a) ∧ ∀ a, Λ (γ.equiv a) = conj (Λ a) := by
  let ν := Representation.trivial ℂ K ℂ
  let j : ν.IntertwiningMap ρ :=
    ⟨LinearMap.toSpanSingleton ℂ B 1, fun k ↦ LinearMap.ext fun a ↦ by
      change a • (1 : B) = ρ k (a • (1 : B))
      rw [map_smul, hone]⟩
  have hji : Function.Injective j := by
    intro x y hxy
    apply sub_eq_zero.mp
    have h : (x - y) • (1 : B) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hxy
    exact (smul_eq_zero.mp h).resolve_right one_ne_zero
  let jR := IntertwiningMap.equivLinearMapAsModule ν ρ j
  let _ : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property jR hji
    (LinearMap.id : ν.asModule →ₗ[ℂ[K]] ν.asModule)
  let f := (IntertwiningMap.equivLinearMapAsModule ρ ν).symm p
  let Λ₀ := f.toLinearMap
  have hΛ₀ : Λ₀ 1 = 1 := by
    have h := LinearMap.congr_fun hp (ν.asModuleEquiv.symm (1 : ℂ))
    change Λ₀ ((1 : ℂ) • (1 : B)) = (1 : ℂ) at h
    simpa only [one_smul] using h
  have hi₀ (k : K) (a : B) : Λ₀ (ρ k a) = Λ₀ a := f.isIntertwining ρ ν k a
  let Λ₁ : B →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ conj (Λ₀ (γ.equiv a))
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by
        rw [γ.equiv.map_smulₛₗ, Λ₀.map_smul]
        change conj (conj c * Λ₀ (γ.equiv a)) = c * conj (Λ₀ (γ.equiv a))
        rw [map_mul, Complex.conj_conj] }
  let Λ := (2 : ℂ)⁻¹ • (Λ₀ + Λ₁)
  refine ⟨Λ, ?_, ?_, ?_⟩
  · change (2 : ℂ)⁻¹ * (Λ₀ 1 + conj (Λ₀ (γ.equiv 1))) = 1
    rw [γ.map_one, hΛ₀, map_one]
    norm_num
  · intro k a
    change (2 : ℂ)⁻¹ * (Λ₀ (ρ k a) + conj (Λ₀ (γ.equiv (ρ k a)))) =
      (2 : ℂ)⁻¹ * (Λ₀ a + conj (Λ₀ (γ.equiv a)))
    rw [hi₀, ← hconj, hi₀]
  · intro a
    change (2 : ℂ)⁻¹ * (Λ₀ (γ.equiv a) + conj (Λ₀ (γ.equiv (γ.equiv a)))) =
      conj ((2 : ℂ)⁻¹ * (Λ₀ a + conj (Λ₀ (γ.equiv a))))
    rw [γ.involutive, map_mul, map_inv₀, map_ofNat, map_add, Complex.conj_conj, add_comm]

/-- The sesquilinear pairing obtained from a real coordinate functional. -/
def coordinateFunctionalForm (Λ : B →ₗ[ℂ] ℂ) : B →ₗ⋆[ℂ] B →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun a b ↦ Λ (γ.equiv a * b))
    (by intro a a' b; simp [add_mul])
    (by intro c a b; simp [map_smulₛₗ, smul_mul_assoc])
    (by intro a b b'; simp [mul_add])
    (by intro c a b; simp [mul_smul_comm])

theorem coordinateFunctionalForm_symm (Λ : B →ₗ[ℂ] ℂ)
    (hreal : ∀ a, Λ (γ.equiv a) = conj (Λ a)) :
    (coordinateFunctionalForm γ Λ).IsSymm := by
  constructor
  intro a b
  change conj (Λ (γ.equiv a * b)) = Λ (γ.equiv b * a)
  rw [← hreal, γ.map_mul, γ.involutive, mul_comm]

theorem coordinateFunctionalForm_invariant (Λ : B →ₗ[ℂ] ℂ)
    (htr : ∀ k a, Λ (ρ k a) = Λ a)
    (hmul : ∀ k a b, ρ k (a * b) = ρ k a * ρ k b)
    (hconj : ∀ k a, ρ k (γ.equiv a) = γ.equiv (ρ k a))
    (k : K) (a b : B) :
    coordinateFunctionalForm γ Λ (ρ k a) (ρ k b) = coordinateFunctionalForm γ Λ a b := by
  change Λ (γ.equiv (ρ k a) * ρ k b) = Λ (γ.equiv a * b)
  rw [← hconj, ← hmul, htr]

end Functional

section Positivity

variable {K A V : Type*} [Group K] [CommRing A] [HopfAlgebra ℂ A]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (γ : CoordinateConjugation A) (π : Representation ℂ K A)
  (ρ : Representation ℂ K V)
  (hρ : ∀ k x y, inner ℂ (ρ k x) (ρ k y) = inner ℂ x y)
  (p : K → (A →ₐ[ℂ] ℂ))
  (hsep : ∀ a b, (∀ k, p k a = p k b) → a = b)
  (hpoint : ∀ k a, p k a = p 1 (π k a))
  (hstar : ∀ k a, p k (γ.equiv a) = conj (p k a))
  (F : ρ.IntertwiningMap π) (Λ : A →ₗ[ℂ] ℂ) (hΛ : Λ 1 = 1)

include hρ hsep hpoint hstar hΛ in
/-- The trace of the compact pairing on a finite invariant subspace is
the squared norm of evaluation there. The equality follows from the
orthonormal basis identity, since every compact translate preserves the
norm of the evaluation functional. -/
private theorem coordinateFunctional_trace_on_stable_space
    (W : Submodule ℂ V) (hW : ∀ k v, v ∈ W → ρ k v ∈ W) :
    ∃ z : W,
      (∀ v : W, inner ℂ z v = p 1 (F v.val)) ∧
      ∑ i, Λ (γ.equiv (F ((stdOrthonormalBasis ℂ W) i).val) *
        F ((stdOrthonormalBasis ℂ W) i).val) = inner ℂ z z := by
  let b := stdOrthonormalBasis ℂ W
  let e : W →ₗ[ℂ] ℂ := (p 1).toLinearMap.comp (F.toLinearMap.comp W.subtype)
  let z := (InnerProductSpace.toDual ℂ W).symm (LinearMap.toContinuousLinearMap e)
  have hz (w : W) : inner ℂ z w = p 1 (F w.val) := InnerProductSpace.toDual_symm_apply
  refine ⟨z, hz, ?_⟩
  let a : A := ∑ i, γ.equiv (F (b i).val) * F (b i).val
  have ha : a = algebraMap ℂ A (inner ℂ z z) := by
    apply hsep
    intro k
    let z' : W := ⟨ρ k⁻¹ z.val, hW k⁻¹ z.val z.property⟩
    have hρz : ρ k z'.val = z.val := Representation.self_inv_apply ρ k _
    have hv (v : W) : p k (F v.val) = inner ℂ z' v := by
      rw [hpoint, ← F.isIntertwining]
      let w : W := ⟨ρ k v.val, hW k v.val v.property⟩
      change p 1 (F w.val) = inner ℂ z' v
      rw [← hz w]
      change inner ℂ z.val (ρ k v.val) = inner ℂ z'.val v.val
      rw [← hρz, hρ]
    have hnorm : inner ℂ z' z' = inner ℂ z z := hρ k⁻¹ _ _
    rw [(p k).commutes]
    change p k (∑ i, γ.equiv (F (b i).val) * F (b i).val) = _
    simp only [map_sum, map_mul, hstar, hv]
    calc
      (∑ i, conj (inner ℂ z' (b i)) * inner ℂ z' (b i)) =
          inner ℂ z' z' := by
        simp only [inner_conj_symm]
        rw [← b.sum_inner_mul_inner z' z']
        exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
      _ = _ := hnorm
  change (∑ i, Λ (γ.equiv (F (b i).val) * F (b i).val)) = _
  rw [← map_sum, show (∑ i, γ.equiv (F (b i).val) * F (b i).val) = a from rfl, ha,
    Algebra.algebraMap_eq_smul_one, map_smul, hΛ, smul_eq_mul, mul_one]

include hρ hsep hpoint hstar hΛ in
/-- A nonzero coefficient in a finite unitary representation has
strictly positive squared norm for the normalized real coordinate
functional. -/
theorem coordinateFunctional_positive_on_unitary_coefficients
    (htr : ∀ k a, Λ (π k a) = Λ a)
    (hreal : ∀ a, Λ (γ.equiv a) = conj (Λ a))
    (hmul : ∀ k a b, π k (a * b) = π k a * π k b)
    (hconj : ∀ k a, π k (γ.equiv a) = γ.equiv (π k a))
    (v : V) (hv : F v ≠ 0) :
    0 < (Λ (γ.equiv (F v) * F v)).re := by
  let bA := coordinateFunctionalForm γ Λ
  let bV := (bA.comp F.toLinearMap).compl₂ F.toLinearMap
  have hBV (k : K) (x y : V) : bV (ρ k x) (ρ k y) = bV x y := by
    change bA (F (ρ k x)) (F (ρ k y)) = bA (F x) (F y)
    rw [F.isIntertwining, F.isIntertwining]
    exact coordinateFunctionalForm_invariant γ π Λ htr hmul hconj k (F x) (F y)
  let T := pairingIntertwiner ρ ρ hρ bV hBV
  have hT (x y : V) : inner ℂ (T x) y = bV x y :=
    pairingIntertwiner_eval ρ ρ hρ bV hBV x y
  have hsym : T.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (T x) y = inner ℂ x (T y)
    rw [hT, ← inner_conj_symm x (T y), hT]
    exact ((coordinateFunctionalForm_symm γ Λ hreal).eq (F y) (F x)).symm
  let d := Module.finrank ℂ V
  let s := hsym.eigenvalues (n := d) rfl
  let e := hsym.eigenvectorBasis (n := d) rfl
  have hnonneg (i : Fin d) : 0 ≤ s i ∧ (F (e i) ≠ 0 → 0 < s i) := by
    let W := Module.End.eigenspace T.toLinearMap (s i : ℂ)
    have hW (k : K) (v : V) (hv : v ∈ W) : ρ k v ∈ W := by
      have he : T v = (s i : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
      apply Module.End.mem_eigenspace_iff.mpr
      change T (ρ k v) = (s i : ℂ) • ρ k v
      rw [T.isIntertwining, he, map_smul]
    letI : Nontrivial W := by
      refine ⟨⟨⟨e i, ?_⟩, 0, fun h ↦ e.orthonormal.ne_zero i (congrArg Subtype.val h)⟩⟩
      exact Module.End.mem_eigenspace_iff.mpr (hsym.apply_eigenvectorBasis rfl i)
    obtain ⟨z, hz, htrace⟩ :=
      coordinateFunctional_trace_on_stable_space γ π ρ hρ p hsep hpoint hstar F Λ hΛ W hW
    let bW := stdOrthonormalBasis ℂ W
    have hb (j : Fin (Module.finrank ℂ W)) :
        Λ (γ.equiv (F (bW j).val) * F (bW j).val) = (s i : ℂ) := by
      change bV (bW j).val (bW j).val = _
      rw [← hT, show T (bW j).val = (s i : ℂ) • (bW j).val from
        Module.End.mem_eigenspace_iff.mp (bW j).property, inner_smul_left,
        Complex.conj_ofReal, show inner ℂ (bW j).val (bW j).val = 1 by
          change inner ℂ (bW j) (bW j) = 1
          rw [inner_self_eq_norm_sq_to_K, bW.orthonormal.1 j]
          norm_num, mul_one]
    have htrW : (Module.finrank ℂ W : ℝ) * s i = (inner ℂ z z).re := by
      have hh := congrArg Complex.re htrace
      simpa only [bW, hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
        Complex.natCast_im, zero_mul, sub_zero] using hh
    have hdim : 0 < (Module.finrank ℂ W : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W))
    have hpos : 0 ≤ (Module.finrank ℂ W : ℝ) * s i := by
      rw [htrW]
      exact inner_self_nonneg (𝕜 := ℂ)
    refine ⟨nonneg_of_mul_nonneg_right hpos hdim, fun hn ↦ ?_⟩
    have hz0 : z ≠ 0 := by
      intro hz0
      apply hn
      apply hsep
      intro k
      rw [map_zero, hpoint, ← F.isIntertwining]
      let x : W := ⟨ρ k (e i), hW k (e i)
        (Module.End.mem_eigenspace_iff.mpr (hsym.apply_eigenvectorBasis rfl i))⟩
      exact (hz x).symm.trans (by rw [hz0, inner_zero_left])
    apply pos_of_mul_pos_right _ hdim.le
    rw [htrW]
    exact (re_inner_self_pos (𝕜 := ℂ)).mpr hz0
  have hsum : (bV v v).re = ∑ i, s i * ‖e.repr v i‖ ^ 2 := by
    rw [← hT, ← e.sum_inner_mul_inner (T v) v, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he : inner ℂ (T v) (e i) =
        (s i : ℂ) * conj (e.repr v i) := by
      calc
        inner ℂ (T v) (e i) = inner ℂ v (T (e i)) := hsym v (e i)
        _ = _ := by
          rw [show T (e i) = (s i : ℂ) • e i from hsym.apply_eigenvectorBasis rfl i,
            inner_smul_right, e.repr_apply_apply, inner_conj_symm]
    rw [he, ← e.repr_apply_apply, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  change 0 < (bV v v).re
  rw [hsum]
  have hterm : ∃ i, e.repr v i ≠ 0 ∧ F (e i) ≠ 0 := by
    by_contra! hn
    apply hv
    rw [← e.sum_repr v, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rcases eq_or_ne (e.repr v i) 0 with hi | hi
    · simp [hi]
    · rw [map_smul, hn i hi, smul_zero]
  obtain ⟨i, hi, hFi⟩ := hterm
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hnonneg j).1 (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos ((hnonneg i).2 hFi)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))⟩

end Positivity

end ClassicalFPP


