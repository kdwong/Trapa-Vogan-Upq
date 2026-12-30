import ClassicalFPP.ParabolicLeviDerivedCharacter
import ClassicalFPP.ParabolicLeviTensorWeights
import ClassicalFPP.LowestWeightVermaFaithfulness

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct BigOperators

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A linear intertwiner of two endomorphisms also intertwines their polynomial evaluations. -/
theorem endomorphism_aeval_intertwines {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (F : X →ₗ[ℂ] Y) (A : Module.End ℂ X) (B : Module.End ℂ Y)
    (h : ∀ x, F (A x) = B (F x)) (p : Polynomial ℂ) (x : X) :
    F ((Polynomial.aeval A p) x) = (Polynomial.aeval B p) (F x) := by
  have hpow (n : ℕ) (x : X) : F ((A ^ n) x) = (B ^ n) (F x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, hpow]

namespace ProperThetaStableParabolic

universe a g w f

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

attribute [local instance] leviDerived_isKilling leviDerivedCartan_isCartan

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Cen" => Subalgebra.center ℂ
local notation "D" => Q.leviDerived
local notation "hD" => Q.leviDerivedCartan
local notation "C_D" => Q.leviDerivedPositiveCartan
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi


variable {F : Type f} [AddCommGroup F] [Module ℂ F]
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  (d : Q.l →ₗ⁅ℂ⁆ Module.End ℂ F)
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)

private theorem weightTensorInclusion_intertwines (η : Module.Dual ℂ Q.leviCenter)
    (u : U Q.l) (x : Q.leviCenterWeightSpace d η ⊗[ℂ] V) :
    let T := TensorProduct.map (Q.leviCenterWeightSpace d η).subtype (LinearMap.id : V →ₗ[ℂ] V)
    T (lift ℂ (diagonalTensorLieAction (Q.leviCenterWeightAction d η) σ) u x) =
      lift ℂ (diagonalTensorLieAction d σ) u (T x) := by
  let T := TensorProduct.map (Q.leviCenterWeightSpace d η).subtype (LinearMap.id : V →ₗ[ℂ] V)
  change T (lift ℂ (diagonalTensorLieAction (Q.leviCenterWeightAction d η) σ) u x) =
    lift ℂ (diagonalTensorLieAction d σ) u (T x)
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing x with
  | «ι» y =>
    rw [lift_ι_apply, lift_ι_apply]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul e v =>
      simp only [T, diagonalTensorLieAction_tmul, map_add, TensorProduct.map_tmul,
        LinearMap.id_apply, Submodule.subtype_apply, Q.leviCenterWeightAction_val]
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
      Module.End.one_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | mul u v hu hv => simp only [map_mul, Module.End.mul_apply, hu, hv]

private theorem diagonal_center_weight (η ξ : Module.Dual ℂ Q.leviCenter)
    (hξ : ∀ (z : Q.leviCenter) (v : V), σ (z : Q.l) v = ξ z • v)
    (z : Q.leviCenter) (x : Q.leviCenterWeightSpace d η ⊗[ℂ] V) :
    diagonalTensorLieAction (Q.leviCenterWeightAction d η) σ (z : Q.l) x = (η + ξ) z • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul e v =>
    have h : Q.leviCenterWeightAction d η (z : Q.l) e = η z • e := by
      apply Subtype.ext
      exact (Q.mem_leviCenterWeightSpace d η e.val).mp e.property z
    rw [diagonalTensorLieAction_tmul, h, hξ, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, LinearMap.add_apply, add_smul]

set_option maxHeartbeats 1100000 in
/-- The diagonal action of an enveloping central element on a finite-dimensional
tensor factor times a Levi module satisfies the polynomial from the shifted
Cartan weights of the finite-dimensional factor. -/
theorem tensor_shiftProduct_aeval_eq_zero_of_leviInfinitesimalCharacter
    {I : Type*} [Fintype I] (M : Module.Basis I ℂ F) (μ : I → Module.Dual ℂ Q.C.h)
    (hM : ∀ (i : I) (x : Q.C.h), d (j x) (M i) = μ i x • M i)
    (lam : Module.Dual ℂ Q.C.h) (p : Cen (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z : Cen (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
      {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι ℂ (x : Q.l) * v})
    (hχ : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation (lam + Q.rhoL)).comp p))
    (z : Cen (U Q.l)) :
    Polynomial.aeval (lift ℂ (diagonalTensorLieAction d σ) z.val)
      (∏ i : I, (Polynomial.X -
        Polynomial.C (cartanEnvelopingEvaluation ((lam + μ i) + Q.rhoL) (p z)))) = 0 := by
  classical
  let a := lift ℂ (diagonalTensorLieAction d σ) z.val
  let f (i : I) : Polynomial ℂ :=
    Polynomial.X - Polynomial.C (cartanEnvelopingEvaluation ((lam + μ i) + Q.rhoL) (p z))
  let ξ := lam.comp Q.leviCenterCartanInclusion
  let lamD := lam.comp Q.leviDerivedCartanInclusion.toLinearMap
  have hs := Q.leviCenter_acts_by_parameter σ lam p hp hχ
  have hDχ := Q.derived_hasInfinitesimalCharacter σ lam p hp hχ
  have hv (i : I) (v : V) : (Polynomial.aeval a (∏ k : I, f k)) (M i ⊗ₜ[ℂ] v) = 0 := by
    let η := Q.leviCenterWeight (μ i)
    let J := {k : I // Q.leviCenterWeight (μ k) = η}
    let W := Q.leviCenterWeightSpace d η
    let T := TensorProduct.map W.subtype (LinearMap.id : V →ₗ[ℂ] V)
    let dW := Q.leviCenterWeightAction d η
    let b := lift ℂ (diagonalTensorLieAction dW σ) z.val
    obtain ⟨Mη, hMη⟩ := Q.exists_leviCenterWeightSpace_basis d M μ hM η
    let : Module.Finite ℂ W := Module.Finite.of_basis Mη
    let μD (k : J) := (μ k.val).comp Q.leviDerivedCartanInclusion.toLinearMap
    let zD := Q.specializeLeviCenter (η + ξ) z
    have hMη' (k : J) (x : hD) :
        dW.comp (D).incl x.val (Mη k) = μD k x • Mη k := by
      apply Subtype.ext
      change d (x.val : Q.l) (Mη k : F) = μD k x • (Mη k : F)
      rw [hMη]
      exact hM k.val (Q.leviDerivedCartanInclusion x)
    have h0 := (C_D).tensor_shiftProduct_aeval_eq_zero_of_infinitesimalCharacter
      (dW.comp (D).incl) (σ.comp (D).incl) Mη μD hMη' lamD hDχ zD
    have hfold (k : J) :
        (C_D).centralCharacter (lamD + μD k) zD =
          cartanEnvelopingEvaluation ((lam + μ k.val) + Q.rhoL) (p z) := by
      rw [Q.centralCharacter_specializeLeviCenter p hp]
      have hν : (lam + μ k.val).comp Q.leviDerivedCartanInclusion.toLinearMap =
          lamD + μD k := LinearMap.add_comp _ _ _
      have hη : (lam + μ k.val).comp Q.leviCenterCartanInclusion = η + ξ := by
        change (lam + μ k.val).comp Q.leviCenterCartanInclusion =
          η + lam.comp Q.leviCenterCartanInclusion
        calc
          _ = lam.comp Q.leviCenterCartanInclusion + Q.leviCenterWeight (μ k.val) :=
            LinearMap.add_comp _ _ _
          _ = _ := by rw [k.property, add_comm]
      have he := Q.leviParameter_split (lam + μ k.val)
      rw [hν, hη] at he
      rw [he]
    have hb : b = lift ℂ (diagonalTensorLieAction (dW.comp (D).incl) (σ.comp (D).incl)) zD.val := by
      unfold b
      rw [Q.lift_eq_derived_comp_specialize (diagonalTensorLieAction dW σ) (η + ξ)
        (Q.diagonal_center_weight d σ η ξ hs), AlgHom.comp_apply]
      have h :
          (diagonalTensorLieAction dW σ).comp (D).incl =
            diagonalTensorLieAction (dW.comp (D).incl) (σ.comp (D).incl) := by
        apply LieHom.ext
        intro u
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y => simp only [LieHom.comp_apply, diagonalTensorLieAction_tmul]
      rw [h]
      rfl
    have hprod : (∏ k : J, (Polynomial.X -
        Polynomial.C ((C_D).centralCharacter (lamD + μD k) zD))) = ∏ k : J, f k.val :=
      Finset.prod_congr rfl (fun k _ ↦ congrArg (fun t ↦ Polynomial.X - Polynomial.C t) (hfold k))
    have hblock : Polynomial.aeval b (∏ k : J, f k.val) = 0 := by
      rw [hb, ← hprod]
      exact h0
    let k : J := ⟨i, rfl⟩
    have hT : T (Mη k ⊗ₜ[ℂ] v) = M i ⊗ₜ[ℂ] v := by
      simp only [T, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply, hMη, k]
    have hzero := endomorphism_aeval_intertwines T b a
      (Q.weightTensorInclusion_intertwines d σ η z.val) (∏ k : J, f k.val) (Mη k ⊗ₜ[ℂ] v)
    rw [hblock, LinearMap.zero_apply, map_zero, hT] at hzero
    have hz0 : (Polynomial.aeval a (∏ k : J, f k.val)) (M i ⊗ₜ[ℂ] v) = 0 :=
      hzero.symm
    have hdvd : (∏ k : J, f k.val) ∣ ∏ k : I, f k := by
      let s := Finset.univ.filter (fun k : I ↦ Q.leviCenterWeight (μ k) = η)
      have he : (∏ k ∈ s, f k) = ∏ k : J, f k.val :=
        Finset.prod_subtype s (by intro k; simp [s]) f
      rw [← he]
      exact Finset.prod_dvd_prod_of_subset s Finset.univ f (Finset.subset_univ s)
    obtain ⟨p', hp'⟩ := hdvd
    rw [hp', mul_comm (∏ k : J, f k.val) p', map_mul, Module.End.mul_apply, hz0, map_zero]
  change (Polynomial.aeval a (∏ k : I, f k)) = 0
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul e v =>
    rw [← M.sum_repr e, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_eq_zero (fun i _ ↦ by
      rw [← TensorProduct.smul_tmul', map_smul, hv, smul_zero])

end ProperThetaStableParabolic

end ClassicalFPP
