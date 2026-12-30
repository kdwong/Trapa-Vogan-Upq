import SharedGK.Subquotients.SubquotientCriterion
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.PairHermitianTranspose
import ClassicalFPP.RationalHermitianForm
import ClassicalFPP.PairHermitianFormDescent
import ClassicalFPP.SectionThreeFormUniqueness

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P) (γ : PairConjugation P)
  (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => restrictedHermitianDual X γ hB hP
local notation "E" => restrictedHermitianEvaluation X γ hB hP
local notation "tr" => restrictedHermitianTranspose γ hB hP

private def dualPairing (f : X ⟶ D) : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ :=
  (LinearMap.comp E (linearMap f)).flip

private theorem dualPairing_apply (f : X ⟶ D) (x y : X.V) :
    dualPairing X γ hB hP f x y = E (linearMap f y) x := rfl

private theorem dualPairing_lie (f : X ⟶ D) (x : g) (v w : X.V) :
    dualPairing X γ hB hP f (X.action x v) w =
      dualPairing X γ hB hP f v (-X.action (γ.lie x) w) := by
  have hi : linearMap f (X.action (γ.lie x) w) = (D).action (γ.lie x) (linearMap f w) :=
    (morphism_intertwines f).1 (γ.lie x) w
  have he := restrictedHermitianDual_action_apply X γ hB hP (γ.lie x) (linearMap f w) v
  rw [γ.involutive x] at he
  simp only [dualPairing_apply, map_neg, hi, he, neg_neg]

private theorem dualPairing_compact (f : X ⟶ D) (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : X.V) :
    dualPairing X γ hB hP f (atPoint (γ.coordinate.point p).ofConv X.coaction v)
      (atPoint p.ofConv X.coaction w) = dualPairing X γ hB hP f v w := by
  have hf := atPoint_natural p.ofConv (linearMap f) (morphism_intertwines f).2.symm w
  rw [dualPairing_apply, ← hf, restrictedHermitianDual_atPoint, ← atPoint_convMul,
    γ.coordinate.point_inv, inv_mul_cancel, atPoint_convOne, dualPairing_apply]

/-- The pairing given by a map to the Hermitian dual descends to a
specified quotient if the two maps have the same kernel and its
normalization on a generating compact isotypic space is Hermitian.
Generation is required only modulo the quotient kernel. -/
theorem exists_descendedForm_of_dualMap_of_lowest_normalization
    {Y : Representations.{u} P} (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (f : X ⟶ D)
    (hf : ∀ x, linearMap f x = 0 ↔ linearMap q x = 0)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (ι : U →ₗ[ℂ] X.V) (p : X.V →ₗ[ℂ] U) (hp : ∀ u, p (ι u) = u)
    (hgen : Submodule.span ℂ (Set.range fun d : UniversalEnvelopingAlgebra ℂ g × U ↦
      UniversalEnvelopingAlgebra.lift ℂ X.action d.1 (ι d.2)) ⊔ (linearMap q).ker = ⊤)
    (dagger : UniversalEnvelopingAlgebra ℂ g → UniversalEnvelopingAlgebra ℂ g)
    (hdagger : Function.Involutive dagger)
    (hAdj : ∀ t v w, E (linearMap f (UniversalEnvelopingAlgebra.lift ℂ X.action t w)) v =
      E (linearMap f w) (UniversalEnvelopingAlgebra.lift ℂ X.action (dagger t) v))
    (horth : ∀ v w, E (linearMap f w) (ι (p v)) = E (linearMap f (ι (p w))) v)
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hnorm : ∀ u v, E (linearMap f (ι v)) (ι u) = b u v) :
    ∃ H : Y.InvariantHermitianForm γ, H.toForm.Nondegenerate ∧
      ∀ v w, H.toForm (linearMap q v) (linearMap q w) = E (linearMap f w) v := by
  let k := tr f
  have he (v w : X.V) : dualPairing X γ hB hP k v w = conj (E (linearMap f v) w) :=
    restrictedHermitianTranspose_evaluation γ hB hP f w v
  have hzero (v : X.V) (hv : v ∈ (linearMap q).ker) (w : X.V) :
      dualPairing X γ hB hP k v w = 0 := by
    rw [he, (hf v).mpr (LinearMap.mem_ker.mp hv), map_zero, LinearMap.zero_apply, map_zero]
  have hsym := SectionThree.form_isSymm_of_enveloping_generation_mod_radical
    (UniversalEnvelopingAlgebra.lift ℂ X.action) dagger hdagger ι p hp (linearMap q).ker hgen
    (dualPairing X γ hB hP k) hzero
    (fun t v w ↦ by simp only [he, hAdj])
    (fun v w ↦ by simp only [he, horth w v]) b hb
    (fun v w ↦ (he _ _).trans ((congrArg conj (hnorm w v)).trans (hb.eq w v)))
  let F : X.InvariantHermitianForm γ :=
    { toForm := dualPairing X γ hB hP k
      hermitian := hsym
      lieInvariant := dualPairing_lie X γ hB hP k
      compactInvariant := dualPairing_compact X γ hB hP k }
  obtain ⟨H, hH, hnd⟩ := F.exists_descendedForm q hq (fun v hv ↦ hzero v (LinearMap.mem_ker.mpr hv))
  refine ⟨H, hnd ?_, fun v w ↦ (hH v w).trans ?_⟩
  · intro v hv
    apply (hf v).mp
    apply restrictedHermitianEvaluation_injective X γ hB hP
    ext w
    have h := hv w
    change dualPairing X γ hB hP k v w = 0 at h
    rw [he] at h
    simpa only [map_zero, LinearMap.zero_apply] using (starRingEnd ℂ).injective (h.trans (map_zero _).symm)
  · change dualPairing X γ hB hP k v w = E (linearMap f w) v
    rw [← hsym.eq w v, he, Complex.conj_conj]

/-- A morphism to the rational Hermitian dual fixed by transposition defines an
invariant Hermitian form. -/
def invariantHermitianFormOfFixedDualMap (f : X ⟶ D) (hf : tr f = f) :
    X.InvariantHermitianForm γ where
  toForm := dualPairing X γ hB hP f
  hermitian := ⟨fun v w ↦ by
    change conj (E (linearMap f w) v) = E (linearMap f v) w
    rw [← restrictedHermitianTranspose_evaluation γ hB hP f v w, hf]⟩
  lieInvariant := dualPairing_lie X γ hB hP f
  compactInvariant := dualPairing_compact X γ hB hP f

private theorem transpose_add (f k : X ⟶ D) :
    tr (f + k) = tr f + tr k := by
  apply hom_ext
  apply LinearMap.ext
  intro v
  apply restrictedHermitianEvaluation_injective X γ hB hP
  apply LinearMap.ext
  intro w
  simp only [linearMap_add, LinearMap.add_apply, map_add, restrictedHermitianTranspose_evaluation]

private theorem transpose_smul (a : ℂ) (f : X ⟶ D) :
    tr (a • f) = conj a • tr f := by
  apply hom_ext
  apply LinearMap.ext
  intro v
  apply restrictedHermitianEvaluation_injective X γ hB hP
  apply LinearMap.ext
  intro w
  simp only [linearMap_smul, LinearMap.smul_apply, map_smul,
    restrictedHermitianTranspose_evaluation, smul_eq_mul, map_mul]

private theorem exists_fixed_dualMap (f : X ⟶ D) (hf : f ≠ 0) :
    ∃ k : X ⟶ D, k ≠ 0 ∧ tr k = k := by
  by_cases hp : f + tr f = 0
  · refine ⟨Complex.I • f, smul_ne_zero Complex.I_ne_zero hf, ?_⟩
    have ht : tr f = -f := eq_neg_of_add_eq_zero_right hp
    rw [transpose_smul, ht, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  · exact ⟨f + tr f, hp, by
      rw [transpose_add, restrictedHermitianTranspose_involutive, add_comm]⟩

private theorem dualPairing_nondegenerate (hX : X.IsIrreducible)
    (f : X ⟶ D) (hf : f ≠ 0) (ht : tr f = f) :
    (dualPairing X γ hB hP f).Nondegenerate := by
  have hb : (dualPairing X γ hB hP f).IsSymm :=
    (invariantHermitianFormOfFixedDualMap X γ hB hP f ht).hermitian
  have hright : (dualPairing X γ hB hP f).SeparatingRight := by
    intro v hv
    have he : E (linearMap f v) = 0 := LinearMap.ext hv
    have hz : linearMap f v = 0 :=
      (restrictedHermitianEvaluation_injective X γ hB hP) (he.trans (E).map_zero.symm)
    exact hX.injective f hf (hz.trans (map_zero (linearMap f)).symm)
  exact ⟨fun v hv ↦ hright v fun w ↦ hb.eq_iff.mp (hv w), hright⟩

/-- A nonzero map from an irreducible algebraic joint module to its rational
Hermitian dual yields a nondegenerate invariant Hermitian form. -/
theorem exists_invariantHermitianForm_of_dualMap (hX : X.IsIrreducible) (f : X ⟶ D) (hf : f ≠ 0) :
    ∃ H : X.InvariantHermitianForm γ, H.toForm.Nondegenerate := by
  obtain ⟨k, hk, ht⟩ := exists_fixed_dualMap X γ hB hP f hf
  exact ⟨invariantHermitianFormOfFixedDualMap X γ hB hP k ht,
    dualPairing_nondegenerate X γ hB hP hX k hk ht⟩

/-- An irreducible algebraic joint module is Hermitian if it is isomorphic to its
rational Hermitian dual. -/
theorem exists_invariantHermitianForm_of_dualIso (hX : X.IsIrreducible) (i : X ≅ D) :
    ∃ H : X.InvariantHermitianForm γ, H.toForm.Nondegenerate := by
  apply exists_invariantHermitianForm_of_dualMap X γ hB hP hX i.hom
  intro hi
  let : Nontrivial X.V := hX.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.V)
  have he := LinearMap.congr_fun (congrArg linearMap i.hom_inv_id) v
  simp only [linearMap_comp, hi, linearMap_zero, LinearMap.comp_apply, LinearMap.zero_apply,
    map_zero, linearMap_id, LinearMap.id_apply] at he
  exact hv he.symm

/-- A pairing with the rational Hermitian dual whose restriction is Hermitian
extends that restriction to an invariant Hermitian form by transposition. -/
theorem exists_invariantHermitianForm_of_restrictedPairing
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    (j : W →ₗ[ℂ] X.V) (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (f : X ⟶ D) (hf : ∀ x y, E (linearMap f (j y)) (j x) = b x y) :
    ∃ H : X.InvariantHermitianForm γ, ∀ x y, H.toForm (j x) (j y) = b x y := by
  let k := (2 : ℂ)⁻¹ • (f + tr f)
  have hk : tr k = k := by
    simp [k, transpose_smul, transpose_add, restrictedHermitianTranspose_involutive, add_comm]
    simp only [map_ofNat]
  refine ⟨invariantHermitianFormOfFixedDualMap X γ hB hP k hk, fun x y ↦ ?_⟩
  change E (linearMap k (j y)) (j x) = b x y
  simp only [k, linearMap_smul, linearMap_add, LinearMap.smul_apply,
    LinearMap.add_apply, map_smul, map_add, restrictedHermitianTranspose_evaluation]
  rw [hf, hf, hb.eq y x]
  simp only [smul_eq_mul]
  ring

/-- Hermitian symmetrization preserves the real diagonal of every invariant
sesquilinear pairing represented by a morphism to the Hermitian dual. -/
theorem exists_invariantHermitianForm_real_diagonal (f : X ⟶ D) :
    ∃ H : X.InvariantHermitianForm γ,
      ∀ x : X.V, (H.toForm x x).re = (E (linearMap f x) x).re := by
  let k := (2 : ℂ)⁻¹ • (f + tr f)
  have hk : tr k = k := by
    simp [k, transpose_smul, transpose_add, restrictedHermitianTranspose_involutive, add_comm]
    simp only [map_ofNat]
  refine ⟨invariantHermitianFormOfFixedDualMap X γ hB hP k hk, ?_⟩
  intro x
  let z := E (linearMap f x) x
  have he : E (linearMap k x) x = (2 : ℂ)⁻¹ * (z + conj z) := by
    simp only [k, z, linearMap_smul, linearMap_add, LinearMap.smul_apply,
      LinearMap.add_apply, map_smul, map_add, restrictedHermitianTranspose_evaluation,
      smul_eq_mul]
  change (E (linearMap k x) x).re = z.re
  rw [he]
  have hz : (2 : ℂ)⁻¹ * (z + conj z) = (z.re : ℂ) := by
    calc
      _ = (z + conj z) / 2 := by ring
      _ = (z.re : ℂ) := (Complex.re_eq_add_conj z).symm
  rw [hz]
  exact Complex.ofReal_re z.re

end ClassicalFPP.Representations
