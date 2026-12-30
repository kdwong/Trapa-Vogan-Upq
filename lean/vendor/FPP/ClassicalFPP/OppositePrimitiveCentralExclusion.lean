import ClassicalFPP.ParabolicLeviTensorPolynomial
import ClassicalFPP.ParabolicCentralWordSeparation
import ClassicalFPP.OppositeInducedInfinitesimalCharacter
import ClassicalFPP.OppositeInducedPrimitive
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g w

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type w} [AddCommGroup V] [Module ℂ V] (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "M" => compactLieInducedModule Q.oppositeParabolic (σ.comp Q.oppositeLeviProjection)

private theorem radicalEnvelopingPositiveToInduced_intertwines_lift
    (n : ℕ) (u : U Q.l) (x : Q.radicalEnvelopingPositive n ⊗[ℂ] V) :
    Q.radicalEnvelopingPositiveToInduced σ n
      (lift (Q.radicalEnvelopingPositiveTensorAction σ n) u x) =
        Umap Q.l.incl u • Q.radicalEnvelopingPositiveToInduced σ n x := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing x with
  | «ι» y =>
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι]
    exact Q.radicalEnvelopingPositiveToInduced_intertwines σ n y x
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      IsScalarTower.algebraMap_smul, map_smul]
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv, add_smul]
  | mul u v hu hv =>
    simp only [map_mul, Module.End.mul_apply, hu, hv, mul_smul]

set_option maxHeartbeats 1100000 in
/-- On the weakly good deformation ray, a nonzero vector annihilated by the
opposite nilradical has the inducing grading eigenvalue whenever it is a
grading eigenvector. The inducing coefficient includes the determinant shift. -/
theorem oppositePrimitive_grade_eq_inducing
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (t : ℝ) (ht : 0 ≤ t)
    (p : Z (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z : Z (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
      {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι (x : Q.l) * v})
    (hχ : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation
      ((lam + ((t : ℂ) + 2) • Q.rhoU) + Q.rhoL)).comp p))
    (s : ℂ) (hs : ∀ v, σ Q.gradingInLevi v = s • v) (c : ℂ)
    (m : M) (hm₀ : m ≠ 0) (hm : ∀ x : Q.oppositeRadical, ι (x : 𝔤) • m = 0)
    (he : ι (Q.grading : 𝔤) • m = c • m) : c = s := by
  classical
  by_contra hcs
  obtain ⟨n, x, hx⟩ := Q.exists_radicalEnvelopingPositive_preimage_of_eigenvector σ s hs c hcs m he
  obtain ⟨I, E, words, hE⟩ := Q.exists_radicalEnvelopingPositive_weight_basis n
  let : Finite I := Module.Finite.finite_basis E
  let _ := Fintype.ofFinite I
  let μ (i : I) := Q.radicalWordWeight (words i)
  let ν := (lam + (t : ℂ) • Q.rhoU) + Q.rhoU
  let ω := ν + Q.rhoU
  obtain ⟨z, hz⟩ := Q.exists_centralElement_distinguishes_radicalWordWeights
    lam hgood t ht words (fun i ↦ (hE i).1)
  let zL := ParabolicPBW.centralProjection Q z
  let evalLevi (v : Module.Dual ℂ Q.C.h) :=
    cartanEnvelopingEvaluation ((ω + v) + Q.rhoL) (p zL)
  let polynomial : Polynomial ℂ := ∏ i : I, (Polynomial.X - Polynomial.C (evalLevi (μ i)))
  have hχ' : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation (ω + Q.rhoL)).comp p) := by
    have hω : lam + ((t : ℂ) + 2) • Q.rhoU = ω := by
      dsimp only [ω, ν]
      rw [add_smul, two_smul]
      abel
    simpa only [hω] using hχ
  have hshift (v : Module.Dual ℂ Q.C.h) :
      evalLevi v = Q.C.centralCharacter (ν + v) z := by
    have hc := DFunLike.congr_fun (Q.leviCartanProjection_comp_centralProjection p hp) z
    change p zL = Q.C.oppositeProjection z at hc
    change cartanEnvelopingEvaluation ((ω + v) + Q.rhoL) (p zL) =
      cartanEnvelopingEvaluation ((ν + v) + Q.C.rho) (Q.C.oppositeProjection z)
    rw [hc, Q.shiftedCartan_eq (ν + v)]
    congr 1
    dsimp only [ω]
    abel_nf
  have hambient := Q.oppositeEnvelopingInduced_hasInfinitesimalCharacter σ _ hχ' z m
  have hact : lift (RationalInduction.action Q.oppositeParabolic (σ.comp Q.oppositeLeviProjection)) =
      Algebra.lsmul ℂ ℂ M := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change lift (RationalInduction.action Q.oppositeParabolic (σ.comp Q.oppositeLeviProjection))
      (ι x) = (Algebra.lsmul ℂ ℂ M) (ι x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [hact] at hambient
  have hzero := hshift 0
  change z.val • m = cartanEnvelopingEvaluation (ω + Q.rhoL) (p zL) • m at hambient
  simp only [evalLevi, add_zero] at hzero
  rw [hzero] at hambient
  let A := Algebra.lsmul ℂ ℂ M (Umap Q.l.incl zL.val)
  have hEigen : A m = Q.C.centralCharacter ν z • m :=
    (Q.oppositePrimitive_centralProjection_smul m hm z).trans hambient
  let T := Q.radicalEnvelopingPositiveToInduced σ n
  let L := lift (Q.radicalEnvelopingPositiveTensorAction σ n) zL.val
  have hpoly : Polynomial.aeval L polynomial = 0 :=
    Q.tensor_shiftProduct_aeval_eq_zero_of_leviInfinitesimalCharacter
      (Q.radicalEnvelopingPositiveAction n) σ E μ (fun i ↦ (hE i).2.2) ω p hp hχ' zL
  have hw := endomorphism_aeval_intertwines T L A
    (Q.radicalEnvelopingPositiveToInduced_intertwines_lift σ n zL.val) polynomial x
  rw [hpoly, LinearMap.zero_apply, map_zero, hx,
    Module.End.aeval_apply_of_mem_apply_eq_smul hEigen] at hw
  have hpEval : polynomial.eval (Q.C.centralCharacter ν z) =
      ∏ i : I, (Q.C.centralCharacter ν z - Q.C.centralCharacter (ν + μ i) z) := by
    change (Polynomial.evalRingHom (Q.C.centralCharacter ν z))
      (∏ i : I, (Polynomial.X - Polynomial.C (evalLevi (μ i)))) = _
    rw [map_prod]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    change (Polynomial.X - Polynomial.C (evalLevi (μ i))).eval (Q.C.centralCharacter ν z) = _
    simp [hshift]
  rw [hpEval] at hw
  have hne : ∀ i : I, Q.C.centralCharacter ν z - Q.C.centralCharacter (ν + μ i) z ≠ 0 :=
    fun i ↦ sub_ne_zero.mpr (hz i)
  exact (smul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hne i)) hm₀) hw.symm

/-- Every nonzero submodule of the opposite enveloping induction meets the
image of the inducing module along the weakly good deformation ray. -/
theorem exists_inducingVector_in_oppositeInduced_submodule
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (t : ℝ) (ht : 0 ≤ t)
    (p : Z (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z : Z (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
      {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι (x : Q.l) * v})
    (hχ : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation
      ((lam + ((t : ℂ) + 2) • Q.rhoU) + Q.rhoL)).comp p))
    (W : Submodule (U 𝔤) M) (hW : W ≠ ⊥) :
    ∃ v : V, v ≠ 0 ∧
      compactLieInducedGenerator Q.oppositeParabolic (σ.comp Q.oppositeLeviProjection) v ∈ W := by
  obtain ⟨s, hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter σ _ hχ
  obtain ⟨c, m, hmem, hm₀, he, hm⟩ := Q.exists_oppositeInduced_primitive σ s hs W hW
  have hc := Q.oppositePrimitive_grade_eq_inducing σ lam hgood t ht p hp hχ s hs c m hm₀ hm he
  have hj := (Q.oppositeInduced_grading_eq_iff σ s hs m).mp (hc ▸ he)
  obtain ⟨v, hv⟩ := hj
  exact ⟨v, fun hv0 ↦ hm₀ (by simpa only [hv0, map_zero] using hv.symm), by rwa [hv]⟩

end ClassicalFPP.ProperThetaStableParabolic
