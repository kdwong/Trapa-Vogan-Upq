import ClassicalFPP.AugmentationIdealPowers
import ClassicalFPP.FiniteCoefficientHopf
import ClassicalFPP.RationalFiniteDual

noncomputable section

open ClassicalFPP.RationalComodule Langlands.AlgebraicGeometry
open TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- A complex algebra derivation preserves nilpotence. -/
theorem derivation_isNilpotent (D : Derivation ℂ B B) {x : B}
    (hx : IsNilpotent x) : IsNilpotent (D x) := by
  have haux (n m : ℕ) (h : x ^ n * (D x) ^ m = 0) : IsNilpotent (D x) := by
    induction n generalizing m with
    | zero => exact ⟨m, by simpa using h⟩
    | succ n ih =>
      apply ih (m + m + 1)
      have hD := congrArg D h
      rw [D.leibniz, D.leibniz_pow (a := x), Nat.succ_sub_one, map_zero] at hD
      have hD' : ((n + 1 : ℕ) : B) * x ^ n * (D x) ^ (m + 1) +
          x ^ (n + 1) * D ((D x) ^ m) = 0 := by
        convert hD using 1 <;>
          simp only [nsmul_eq_mul, smul_eq_mul, pow_succ', Nat.succ_eq_add_one] <;> ring
      have hmul := congrArg (fun y : B ↦ y * (D x) ^ m) hD'
      have hcoeff : IsUnit (((n + 1 : ℕ) : B)) := by
        simpa only [map_natCast] using
          (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) :
            ((n + 1 : ℕ) : ℂ) ≠ 0)).map (algebraMap ℂ B)
      apply hcoeff.mul_right_eq_zero.mp
      calc
        _ = ((((n + 1 : ℕ) : B) * x ^ n * (D x) ^ (m + 1) +
            x ^ (n + 1) * D ((D x) ^ m)) * (D x) ^ m) -
            (x ^ (n + 1) * (D x) ^ m) * D ((D x) ^ m) := by
          simp only [pow_add, pow_one]
          ring
        _ = 0 := by rw [hmul, h, zero_mul, zero_mul, sub_self]
  obtain ⟨n, hn⟩ := hx
  exact haux n 0 (by simpa using hn)

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

local notation "𝔪" => hopfAugmentationIdeal ℂ B

/-- A Noetherian coordinate algebra has a finite-dimensional cotangent
space at the augmentation. -/
theorem finiteDimensional_cotangent_of_noetherian [IsNoetherianRing B] :
    FiniteDimensional ℂ (𝔪).Cotangent := by
  classical
  let q := (𝔪).toCotangent.restrictScalars ℂ
  have hmul (a : B) (x : 𝔪) : q (a • x) = Coalgebra.counit (R := ℂ) a • q x := by
    have hm : a - algebraMap ℂ B (Coalgebra.counit (R := ℂ) a) ∈ 𝔪 := by
      change (Bialgebra.counitAlgHom ℂ B)
        (a - algebraMap ℂ B (Coalgebra.counit (R := ℂ) a)) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply]
      exact sub_self (Coalgebra.counit (R := ℂ) a)
    have he := Ideal.Cotangent.smul_eq_zero_of_mem hm (q x)
    rw [sub_smul, algebraMap_smul] at he
    exact (map_smul (𝔪).toCotangent a x).trans (sub_eq_zero.mp he)
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (⊤ : Submodule B 𝔪))
  let S := Submodule.span ℂ (q '' (s : Set 𝔪))
  have hS : S = ⊤ := by
    apply top_unique
    intro y hy
    clear hy
    obtain ⟨x, rfl⟩ := (𝔪).toCotangent_surjective y
    have hx : x ∈ Submodule.span B (s : Set 𝔪) := hs.symm ▸ Submodule.mem_top
    change q x ∈ S
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul a x _ hx => rw [hmul]; exact S.smul_mem _ hx
  exact Module.Finite.of_fg_top ⟨s.image q, by rwa [Finset.coe_image]⟩

private abbrev regularCoaction : TauCeti.Comodule ℂ B B := inferInstance

private def rightTranslate (p : B →ₐ[ℂ] ℂ) : B →ₐ[ℂ] B :=
  (Algebra.TensorProduct.rid ℂ ℂ B).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ B) p).comp (Bialgebra.comulAlgHom ℂ B))

private theorem rightTranslate_apply (p : B →ₐ[ℂ] ℂ) (x : B) :
    rightTranslate p x = atPoint p regularCoaction x := by
  change (Algebra.TensorProduct.rid ℂ ℂ B)
      (Algebra.TensorProduct.map (AlgHom.id ℂ B) p (Coalgebra.comul (R := ℂ) x)) =
    LinearMap.tensorComponent p.toLinearMap (Coalgebra.comul (R := ℂ) x)
  induction Coalgebra.comul (R := ℂ) x using TensorProduct.induction_on with
  | zero => simp
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul a b =>
    simp [LinearMap.tensorComponent_tmul]

private theorem counit_rightTranslate (p : B →ₐ[ℂ] ℂ) (x : B) :
    Coalgebra.counit (R := ℂ) (rightTranslate p x) = p x := by
  rw [rightTranslate_apply]
  change Coalgebra.counit (R := ℂ) (LinearMap.tensorComponent p.toLinearMap
      (Coalgebra.comul (R := ℂ) x)) = p x
  have h (t : B ⊗[ℂ] B) :
      Coalgebra.counit (R := ℂ) (LinearMap.tensorComponent p.toLinearMap t) =
        p (TensorProduct.lid ℂ B ((Coalgebra.counit (R := ℂ)).rTensor B t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul a b =>
      simp only [LinearMap.tensorComponent_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        AlgHom.toLinearMap_apply, map_smul, smul_eq_mul, mul_comm]
  exact (h (Coalgebra.comul (R := ℂ) x)).trans
    (congrArg p (matrixCoefficient_counit_self (R := ℂ) x))

private theorem rightTranslate_inverse_apply (p : WithConv (B →ₐ[ℂ] ℂ)) (x : B) :
    rightTranslate p.ofConv (rightTranslate p⁻¹.ofConv x) = x := by
  rw [rightTranslate_apply, rightTranslate_apply, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne]

/-- The coordinate Hopf algebra of an affine complex group scheme of
finite type is reduced. -/
theorem isReduced_finiteType_hopf [Algebra.FiniteType ℂ B] : IsReduced B := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  letI : FiniteDimensional ℂ (𝔪).Cotangent := finiteDimensional_cotangent_of_noetherian
  have hpow (a : B) (ha : IsNilpotent a) (n : ℕ) : a ∈ 𝔪 ^ n := by
    apply invariantDerivationStableIdeal_le_powers (nilradical B) ?_ ?_ n (mem_nilradical.mpr ha)
    · intro b hb
      change (Coalgebra.counit (R := ℂ) b) = 0
      exact ((mem_nilradical.mp hb).map (Bialgebra.counitAlgHom ℂ B)).eq_zero
    · intro D b hb
      exact mem_nilradical.mpr (derivation_isNilpotent D.val (mem_nilradical.mp hb))
  constructor
  intro x hx
  by_contra hne
  let I : Ideal B := (LinearMap.mul B B x).ker
  have hI : I ≠ ⊤ := by
    intro h
    have hm : (1 : B) ∈ I := by rw [h]; exact Submodule.mem_top
    exact hne (by simpa [I] using LinearMap.mem_ker.mp hm)
  obtain ⟨m, hm, hmI⟩ := I.exists_le_maximal hI
  letI : m.IsMaximal := hm
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  letI := isJacobsonRing_of_finiteType (A := ℂ) (B := B)
  letI := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ m)
  let e : (B ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let p := e.comp (Ideal.Quotient.mkₐ ℂ m)
  let P := toConv p
  let y := rightTranslate p x
  have hy : IsNilpotent y := hx.map (rightTranslate p)
  have hy' : y ∈ (⨅ n : ℕ, 𝔪 ^ n • ⊤ : Submodule B B) := by
    rw [Submodule.mem_iInf]
    intro n
    rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    exact hpow y hy n
  obtain ⟨a, ha⟩ := ((𝔪).mem_iInf_smul_pow_eq_bot_iff y).mp hy'
  change (a : B) * y = y at ha
  let f := rightTranslate P⁻¹.ofConv
  have hyx : f y = x := by
    simpa only [inv_inv, P, ofConv_toConv, f, y] using rightTranslate_inverse_apply P⁻¹ x
  have hax : f a * x = x := by simpa only [map_mul, hyx] using congrArg f ha
  have hI' : 1 - f a ∈ I := by
    change x * (1 - f a) = 0
    rw [mul_sub, mul_one, mul_comm x (f a), hax, sub_self]
  have hpm : p (1 - f a) = 0 := by
    change e (Ideal.Quotient.mk m (1 - f a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hmI hI'), map_zero]
  have hpa : p (f a) = 0 := by
    have h := counit_rightTranslate p (f a)
    change Coalgebra.counit (R := ℂ)
      (rightTranslate P.ofConv (rightTranslate P⁻¹.ofConv a)) = p (f a) at h
    rw [rightTranslate_inverse_apply] at h
    exact h.symm.trans a.property
  rw [map_sub, map_one, hpa, sub_zero] at hpm
  exact one_ne_zero hpm

/-- Reducedness also holds without finite type. A nilpotent lies in the
finite-type Hopf algebra of some finite-dimensional regular coefficient. -/
theorem isReduced_hopf_overComplex : IsReduced B := by
  constructor
  intro x hx
  obtain ⟨D, hD, hmem⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_of_setFinite
      (k := ℂ) (C := B) {x} (by simp)
  letI : Module.Finite ℂ D.toSubmodule := hD
  let N := D.toRegularSubcomodule
  letI : Module.Finite ℂ N := D.toRegularSubcomodule_finite
  let b := Module.finBasis ℂ N
  let f := coefficientHopfInclusion (B := B) b
  have hf : Function.Injective f := coefficientHopfInclusion_injective b
  have h := matrixCoefficient_mem_range_coefficientHopfInclusion (B := B) b
    ((Coalgebra.counit (R := ℂ) (A := B)).comp (SMulMemClass.subtype N))
    (⟨x, hmem (by simp)⟩ : N)
  rw [matrixCoefficient_counit_comp_subtype N] at h
  obtain ⟨y, rfl⟩ := h
  letI : IsReduced (coefficientHopfAlgebra (B := B) b) := isReduced_finiteType_hopf
  obtain ⟨n, hn⟩ := hx
  have hy : IsNilpotent y := ⟨n, hf (by
    rw [map_pow, map_zero]
    exact hn)⟩
  rw [hy.eq_zero, map_zero]

end ClassicalFPP.RationalComodule
