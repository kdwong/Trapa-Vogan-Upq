import ClassicalFPP.EnvelopingCharacterTranslation
import ClassicalFPP.InfinitesimalCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanWeightBasis
import Mathlib.Algebra.Polynomial.Eval.Subring

noncomputable section

open UniversalEnvelopingAlgebra
open scoped BigOperators Polynomial

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*} [LieRing H] [LieAlgebra ℂ H] [LieModule.IsTrivial H H]

local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The enveloping algebra of an abelian Lie algebra is commutative. -/
@[instance_reducible] private def abelianEnvelopingCommRing : CommRing (U H) where
  __ := (inferInstance : Ring (U H))
  mul_comm x y := by
    have hgen (a : H) (y : U H) : Commute (ι ℂ a) y := by
      induction y using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
      | «ι» b =>
        apply sub_eq_zero.mp
        rw [← Ring.lie_def, ← (ι ℂ : H →ₗ⁅ℂ⁆ U H).map_lie, LieModule.IsTrivial.trivial, map_zero]
      | algebraMap c => exact (Algebra.commutes c _).symm
      | add a b ha hb => exact ha.add_right hb
      | mul a b ha hb => exact ha.mul_right hb
    change Commute x y
    induction x using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» a => exact hgen a y
    | algebraMap c => exact Algebra.commutes c _
    | add a b ha hb => exact ha.add_left hb
    | mul a b ha hb => exact ha.mul_left hb

private def abelianLieCharacter (lam : Module.Dual ℂ H) : H →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := lam
  map_lie' := by
    intro x y
    change lam ⁅x, y⁆ = ⁅lam x, lam y⁆
    rw [LieModule.IsTrivial.trivial, map_zero, Ring.lie_def, mul_comm, sub_self]

/-- Evaluation of the Cartan enveloping algebra at a linear functional. -/
def cartanEnvelopingEvaluation (lam : Module.Dual ℂ H) : U H →ₐ[ℂ] ℂ :=
  lift ℂ (abelianLieCharacter lam)

@[simp] theorem cartanEnvelopingEvaluation_ι (lam : Module.Dual ℂ H) (x : H) :
    cartanEnvelopingEvaluation lam (ι ℂ x) = lam x := by
  rw [cartanEnvelopingEvaluation, lift_ι_apply]
  rfl

private def cartanEnvelopingTranslate (μ : Module.Dual ℂ H) : U H →ₐ[ℂ] U H :=
  characterTranslation (abelianLieCharacter μ) 1

@[simp] private theorem cartanEnvelopingTranslate_ι (μ : Module.Dual ℂ H) (x : H) :
    cartanEnvelopingTranslate μ (ι ℂ x) = ι ℂ x + algebraMap ℂ (U H) (μ x) := by
  simp only [cartanEnvelopingTranslate, characterTranslation_ι, one_mul]
  rfl

private theorem evaluation_comp_translate (lam μ : Module.Dual ℂ H) :
    (cartanEnvelopingEvaluation lam).comp (cartanEnvelopingTranslate μ) =
      cartanEnvelopingEvaluation (lam + μ) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change cartanEnvelopingEvaluation lam (cartanEnvelopingTranslate μ (ι ℂ x)) =
    cartanEnvelopingEvaluation (lam + μ) (ι ℂ x)
  simp only [cartanEnvelopingTranslate_ι, map_add, AlgHom.commutes, cartanEnvelopingEvaluation_ι,
    Algebra.algebraMap_self, RingHom.id_apply, LinearMap.add_apply]

private theorem translate_comp_of_linear_action
    (A : U H ≃ₐ[ℂ] U H) (a : H →ₗ[ℂ] H)
    (hA : ∀ x, A (ι ℂ x) = ι ℂ (a x)) (μ : Module.Dual ℂ H) :
    A.toAlgHom.comp (cartanEnvelopingTranslate (μ.comp a)) =
      (cartanEnvelopingTranslate μ).comp A.toAlgHom := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change A (cartanEnvelopingTranslate (μ.comp a) (ι ℂ x)) =
    cartanEnvelopingTranslate μ (A (ι ℂ x))
  rw [cartanEnvelopingTranslate_ι, map_add, AlgEquiv.commutes, hA, cartanEnvelopingTranslate_ι]
  rfl

/-- A permutation-invariant family of weight translations of an invariant
Cartan polynomial gives a polynomial over the source of the invariant projection. -/
theorem exists_centralShiftPolynomial
    {W I Z : Type*} [Fintype I] [CommRing Z] [Algebra ℂ Z]
    (A : W → U H ≃ₐ[ℂ] U H) (a : W → H →ₗ[ℂ] H)
    (hA : ∀ w x, A w (ι ℂ x) = ι ℂ (a w x))
    (p : Z →ₐ[ℂ] U H)
    (hp : p.range = ⨅ w : W, AlgHom.equalizer (A w).toAlgHom (AlgHom.id ℂ (U H)))
    (μ : I → Module.Dual ℂ H)
    (hμ : ∀ w : W, ∃ e : Equiv.Perm I, ∀ i, μ (e i) = (μ i).comp (a w))
    (z : Z) :
    ∃ q : Polynomial Z, ∀ lam : Module.Dual ℂ H,
      q.map ((cartanEnvelopingEvaluation lam).comp p).toRingHom =
        ∏ i : I, (Polynomial.X - Polynomial.C (cartanEnvelopingEvaluation (lam + μ i) (p z))) := by
  classical
  let _ := abelianEnvelopingCommRing (H := H)
  let f (i : I) := Polynomial.X - Polynomial.C (cartanEnvelopingTranslate (μ i) (p z))
  let P : Polynomial (U H) := ∏ i : I, f i
  have hz (w : W) : A w (p z) = p z := by
    have hm : p z ∈ p.range := ⟨z, rfl⟩
    rw [hp, Algebra.mem_iInf] at hm
    exact hm w
  have hP (w : W) : P.map (A w).toAlgHom.toRingHom = P := by
    obtain ⟨e, he⟩ := hμ w
    change (∏ i : I, f i).map (A w).toAlgHom.toRingHom = ∏ i : I, f i
    rw [Polynomial.map_prod]
    symm
    apply Fintype.prod_equiv e
    intro i
    have hs : A w (cartanEnvelopingTranslate (μ (e i)) (p z)) =
        cartanEnvelopingTranslate (μ i) (p z) := by
      rw [he i]
      have hh := DFunLike.congr_fun (translate_comp_of_linear_action (A w) (a w) (hA w) (μ i)) (p z)
      change A w (cartanEnvelopingTranslate ((μ i).comp (a w)) (p z)) =
        cartanEnvelopingTranslate (μ i) (A w (p z)) at hh
      rwa [hz w] at hh
    simp only [f, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom, hs]
  have hcoeff (n : ℕ) : P.coeff n ∈ p.range := by
    rw [hp, Algebra.mem_iInf]
    intro w
    change A w (P.coeff n) = P.coeff n
    have h := congrArg (fun F : Polynomial (U H) ↦ F.coeff n) (hP w)
    change (P.map (A w).toAlgHom.toRingHom).coeff n = P.coeff n at h
    rw [Polynomial.coeff_map] at h
    exact h
  have hLift : P ∈ (Polynomial.mapRingHom p.toRingHom).rangeS :=
    (Polynomial.mem_map_rangeS _).mpr hcoeff
  obtain ⟨q, hq⟩ := hLift
  change q.map p.toRingHom = P at hq
  refine ⟨q, fun lam ↦ ?_⟩
  let ev := cartanEnvelopingEvaluation lam
  have hc : ((ev.comp p).toRingHom) = ev.toRingHom.comp p.toRingHom := rfl
  rw [hc, ← Polynomial.map_map, hq]
  change (∏ i : I, f i).map ev.toRingHom = _
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hi : ev (cartanEnvelopingTranslate (μ i) (p z)) =
      cartanEnvelopingEvaluation (lam + μ i) (p z) :=
    DFunLike.congr_fun (evaluation_comp_translate lam (μ i)) (p z)
  simp only [f, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact congrArg (fun c : ℂ ↦ Polynomial.X - Polynomial.C c) hi

namespace PositiveCartan

open LieAlgebra Langlands.RealCoveringGroups

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

/-- The product of the shifted central scalars is obtained by specializing a
single polynomial with coefficients in the enveloping-algebra center. -/
theorem exists_tensorShiftPolynomial
    {I : Type*} [Fintype I] (μ : I → Module.Dual ℂ C.h)
    (hμ : ∀ w : C.rootSystem.weylGroup, ∃ e : Equiv.Perm I, ∀ i,
      RootPairing.Equiv.weightHom C.rootSystem w.1 (μ i) = μ (e i))
    (z : C.Center) :
    ∃ q : Polynomial C.Center, ∀ lam : Module.Dual ℂ C.h,
      q.map (C.centralCharacter lam).toRingHom =
        ∏ i : I, (Polynomial.X - Polynomial.C (C.centralCharacter (lam + μ i) z)) := by
  have hp₀ := (existsUnique_opposite_harishChandra_projection_positive
    C.h C.positiveElement C.regular).exists.choose_spec
  obtain ⟨T, σ, hT, hσ, hp, _⟩ := opposite_harishChandra_surjective
    C.h C.positiveElement C.regular C.oppositeProjection hp₀
  let p := T.toAlgHom.comp C.oppositeProjection
  let a (w : C.rootSystem.weylGroup) :=
    (RootPairing.Equiv.coweightEquiv C.rootSystem C.rootSystem (w⁻¹).1).toLinearMap
  have hperm (w : C.rootSystem.weylGroup) :
      ∃ e : Equiv.Perm I, ∀ i, μ (e i) = (μ i).comp (a w) := by
    obtain ⟨e, he⟩ := hμ w⁻¹
    refine ⟨e, fun i ↦ LinearMap.ext fun x ↦ ?_⟩
    rw [← he i]
    exact DFunLike.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply
      C.rootSystem C.rootSystem x (w⁻¹ : C.rootSystem.weylGroup).1.toHom) (μ i)
  have he (lam : Module.Dual ℂ C.h) :
      (cartanEnvelopingEvaluation lam).comp p = C.centralCharacter lam := by
    change (cartanEnvelopingEvaluation lam).comp (T.toAlgHom.comp C.oppositeProjection) = _
    unfold PositiveCartan.centralCharacter
    rw [← AlgHom.comp_assoc]
    congr 1
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, lift_ι_apply]
    change cartanEnvelopingEvaluation lam (T (ι ℂ x)) = (lam + C.rho) x
    rw [hT, map_add, AlgHom.commutes, cartanEnvelopingEvaluation_ι]
    rfl
  obtain ⟨q, hq⟩ := exists_centralShiftPolynomial (fun w ↦ σ w) a hσ p hp μ hperm z
  refine ⟨q, fun lam ↦ ?_⟩
  rw [← he lam, hq]
  apply Finset.prod_congr rfl
  intro i _
  have h := DFunLike.congr_fun (he (lam + μ i)) z
  exact congrArg (fun c : ℂ ↦ Polynomial.X - Polynomial.C c) h

/-- The central polynomial for the Cartan weight basis of a finite-dimensional
Lie algebra representation. -/
theorem exists_tensorShiftPolynomial_of_weight_basis
    {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (B : Module.Basis I ℂ V) (μ : I → Module.Dual ℂ C.h)
    (hB : ∀ i (x : C.h), d (x : g) (B i) = μ i x • B i) (z : C.Center) :
    ∃ q : Polynomial C.Center, ∀ lam : Module.Dual ℂ C.h,
      q.map (C.centralCharacter lam).toRingHom =
        ∏ i : I, (Polynomial.X - Polynomial.C (C.centralCharacter (lam + μ i) z)) := by
  let _ := LieRingModule.compLieHom V d
  let _ := LieModule.compLieHom V d
  exact C.exists_tensorShiftPolynomial μ
    (fun w ↦ exists_perm_of_cartan_weight_basis_weyl C.h C.rootBase w B μ hB) z

end PositiveCartan

end ClassicalFPP
