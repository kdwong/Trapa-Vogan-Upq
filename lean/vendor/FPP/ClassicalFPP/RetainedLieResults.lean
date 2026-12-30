import SharedGK.Modules.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Linarith
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.HighestWeightVector
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientRootNormalization

/-!
# Lie algebra results used by the cohomological induction theorem

These are the original proofs of the five missing source dependencies,
restricted to the adjoint, the skew trace, highest vectors and the complex
derived Cartan. 
-/

noncomputable section

open LieAlgebra MulOpposite UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

local notation "𝔤" => ℂ ⊗[ℝ] L
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ

/-- Conjugation of a complexified real Lie algebra acts by conjugation
on the scalar and fixes the real Lie algebra.
-/
def complexificationConjugation : 𝔤 →ₗ⁅ℝ⁆ 𝔤 :=
  LieAlgebra.ExtendScalars.map Complex.conjAe.toAlgHom (LieHom.id : L →ₗ⁅ℝ⁆ L)

@[simp] theorem complexificationConjugation_tmul (c : ℂ) (X : L) :
    complexificationConjugation L (c ⊗ₜ[ℝ] X) = conj c ⊗ₜ[ℝ] X := rfl

theorem complexificationConjugation_smul (c : ℂ) (z : 𝔤) :
    complexificationConjugation L (c • z) = conj c • complexificationConjugation L z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a X =>
      rw [TensorProduct.smul_tmul', complexificationConjugation_tmul,
        complexificationConjugation_tmul, TensorProduct.smul_tmul']
      simp only [smul_eq_mul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

@[simp] theorem complexificationConjugation_involutive (z : 𝔤) :
    complexificationConjugation L (complexificationConjugation L z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a X => simp only [complexificationConjugation_tmul, Complex.conj_conj]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
private def complexEnvelopingAdjointLieHom :
    let _ : Algebra ℂ (U)ᵐᵒᵖ := Algebra.compHom (U)ᵐᵒᵖ (starRingEnd ℂ)
    𝔤 →ₗ⁅ℂ⁆ (U)ᵐᵒᵖ := by
  intro h
  letI : Algebra ℂ (U)ᵐᵒᵖ := h
  refine
    { toFun := fun x ↦ -op (ιU (complexificationConjugation L x))
      map_add' := fun x y ↦ by simp only [map_add, op_add, neg_add]
      map_smul' := ?_
      map_lie' := ?_ }
  · intro c x
    apply unop_injective
    change -ιU (complexificationConjugation L (c • x)) =
      conj c • (-ιU (complexificationConjugation L x))
    rw [complexificationConjugation_smul, map_smul, smul_neg]
  · intro x y
    change -op (ιU (complexificationConjugation L ⁅x, y⁆)) =
      ⁅-op (ιU (complexificationConjugation L x)), -op (ιU (complexificationConjugation L y))⁆
    rw [(complexificationConjugation L).map_lie, (UniversalEnvelopingAlgebra.ι ℂ).map_lie]
    apply unop_injective
    simp only [LieRing.of_associative_ring_bracket, unop_neg, unop_op,
      unop_sub, unop_mul, neg_mul_neg, neg_sub]

set_option backward.isDefEq.respectTransparency false in
private def complexEnvelopingAdjointHom : U →+* (U)ᵐᵒᵖ := by
  let : Algebra ℂ (U)ᵐᵒᵖ := Algebra.compHom (U)ᵐᵒᵖ (starRingEnd ℂ)
  exact (UniversalEnvelopingAlgebra.lift ℂ (complexEnvelopingAdjointLieHom L)).toRingHom

/-- The adjoint of an element of the complex enveloping algebra of a
real Lie algebra extends minus conjugation and reverses multiplication.
-/
def complexEnvelopingAdjoint (u : U) : U :=
  unop (complexEnvelopingAdjointHom L u)

@[simp] theorem complexEnvelopingAdjoint_add (u v : U) :
    complexEnvelopingAdjoint L (u + v) =
      complexEnvelopingAdjoint L u + complexEnvelopingAdjoint L v := by
  simp only [complexEnvelopingAdjoint, map_add, unop_add]

@[simp] theorem complexEnvelopingAdjoint_neg (u : U) :
    complexEnvelopingAdjoint L (-u) = -complexEnvelopingAdjoint L u := by
  simp only [complexEnvelopingAdjoint, map_neg, unop_neg]

@[simp] theorem complexEnvelopingAdjoint_mul (u v : U) :
    complexEnvelopingAdjoint L (u * v) =
      complexEnvelopingAdjoint L v * complexEnvelopingAdjoint L u := by
  simp only [complexEnvelopingAdjoint, map_mul, unop_mul]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem complexEnvelopingAdjoint_ι (z : 𝔤) :
    complexEnvelopingAdjoint L (ιU z) = -ιU (complexificationConjugation L z) := by
  let : Algebra ℂ (U)ᵐᵒᵖ := Algebra.compHom (U)ᵐᵒᵖ (starRingEnd ℂ)
  change unop (UniversalEnvelopingAlgebra.lift ℂ (complexEnvelopingAdjointLieHom L) (ιU z)) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem complexEnvelopingAdjoint_algebraMap (c : ℂ) :
    complexEnvelopingAdjoint L (algebraMap ℂ U c) = algebraMap ℂ U (conj c) := by
  let : Algebra ℂ (U)ᵐᵒᵖ := Algebra.compHom (U)ᵐᵒᵖ (starRingEnd ℂ)
  change unop (UniversalEnvelopingAlgebra.lift ℂ (complexEnvelopingAdjointLieHom L)
    (algebraMap ℂ U c)) = _
  rw [AlgHom.commutes]
  rfl

/-- The adjoint on the complex enveloping algebra is involutive.
-/
@[simp] theorem complexEnvelopingAdjoint_involutive (u : U) :
    complexEnvelopingAdjoint L (complexEnvelopingAdjoint L u) = u := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι z => simp only [complexEnvelopingAdjoint_ι, complexEnvelopingAdjoint_neg,
      complexificationConjugation_involutive, neg_neg]
  | algebraMap c => simp only [complexEnvelopingAdjoint_algebraMap, Complex.conj_conj]
  | add u v hu hv => simp only [complexEnvelopingAdjoint_add, hu, hv]
  | mul u v hu hv => simp only [complexEnvelopingAdjoint_mul, hu, hv]

end Langlands.RealCoveringGroups
end

noncomputable section

open UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔤(" L ")" => ℂ ⊗[ℝ] L
local notation "U(" L ")" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
local notation "Z(" L ")" => Subalgebra.center ℂ (U(L))

section Algebra

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

@[simp] theorem complexEnvelopingAdjoint_zero : complexEnvelopingAdjoint L (0 : U(L)) = 0 := by
  simpa only [map_zero] using complexEnvelopingAdjoint_algebraMap L (0 : ℂ)

@[simp] theorem complexEnvelopingAdjoint_one : complexEnvelopingAdjoint L (1 : U(L)) = 1 := by
  simpa only [map_one] using complexEnvelopingAdjoint_algebraMap L (1 : ℂ)

theorem complexEnvelopingAdjoint_smul (c : ℂ) (u : U(L)) :
    complexEnvelopingAdjoint L (c • u) = conj c • complexEnvelopingAdjoint L u := by
  rw [Algebra.smul_def, complexEnvelopingAdjoint_mul, complexEnvelopingAdjoint_algebraMap,
    ← Algebra.commutes, ← Algebra.smul_def]

end Algebra
end Langlands.RealCoveringGroups
end

noncomputable section
namespace Langlands.RealCoveringGroups

/-- An endomorphism skew with respect to a nondegenerate bilinear form on a
finite-dimensional real vector space has trace zero.
-/
theorem trace_eq_zero_of_bilinForm_skew
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (A : Module.End ℝ V) (hA : ∀ x y, B (A x) y = -B x (A y)) :
    LinearMap.trace ℝ V A = 0 := by
  let d := B.toDual hB
  have hc : d.conj A = -(Module.Dual.transpose (R := ℝ) A) := by
    ext f y
    change B (A (d.symm f)) y = -(f (A y))
    rw [hA, LinearMap.BilinForm.apply_toDual_symm_apply]
  have ht := LinearMap.trace_conj' A d
  rw [hc, map_neg (LinearMap.trace ℝ (Module.Dual ℝ V)), LinearMap.trace_transpose'] at ht
  linarith only [ht]

end Langlands.RealCoveringGroups
end

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- A maximal generalized weight supplies an ordinary highest-weight vector
annihilated by the constructed positive generalized root subalgebra.
-/
theorem exists_highestWeightVector_positiveRootSubalgebra
    [FiniteDimensional ℂ V] [Nontrivial V]
    (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h] (H₀ : h) :
    ∃ highest : Module.Dual ℂ h, ∃ v : V,
      IsHighestWeightVector h (positiveRootSubalgebra h H₀) highest v := by
  classical
  let : Nonempty (LieModule.Weight ℂ h V) := by
    by_contra! hn
    simpa only [iSup_of_empty, bot_ne_top] using LieModule.iSup_genWeightSpace_eq_top' ℂ h V
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (LieModule.Weight ℂ h V)) (fun ψ ↦ (ψ H₀).re) Finset.univ_nonempty
  obtain ⟨v, hv, hact⟩ := LieModule.exists_forall_lie_eq_smul ℂ h V χ
  have hvWeight : v ∈ LieModule.weightSpace V (χ : h → ℂ) :=
    (LieModule.mem_weightSpace _ _).mpr hact
  have hvGen : v ∈ LieModule.genWeightSpace V (χ : h → ℂ) :=
    LieModule.weightSpace_le_genWeightSpace V (χ : h → ℂ) hvWeight
  let P : Submodule ℂ L :=
    { carrier := {X | ⁅X, v⁆ = 0}
      zero_mem' := zero_lie v
      add_mem' := by
        intro X Y hX hY
        change ⁅X, v⁆ = 0 at hX
        change ⁅Y, v⁆ = 0 at hY
        change ⁅X + Y, v⁆ = 0
        rw [add_lie, hX, hY, add_zero]
      smul_mem' := by
        intro c X hX
        change ⁅X, v⁆ = 0 at hX
        change ⁅c • X, v⁆ = 0
        rw [smul_lie, hX, smul_zero] }
  have hkill (a : Module.Dual ℂ h) (ha : 0 < (a H₀).re)
      (X : L) (hX : X ∈ rootSpace h (a : h → ℂ)) : X ∈ P := by
    change ⁅X, v⁆ = 0
    by_contra hn
    have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hX hvGen
    change ⁅X, v⁆ ∈ LieModule.genWeightSpace V
      ((a + χ.toLinear : Module.Dual ℂ h) : h → ℂ) at hm
    have hg : LieModule.genWeightSpace V
        ((a + χ.toLinear : Module.Dual ℂ h) : h → ℂ) ≠ ⊥ := by
      intro he
      exact hn (by simpa only [he, LieSubmodule.mem_bot] using hm)
    let ψ : LieModule.Weight ℂ h V := ⟨a + χ.toLinear, hg⟩
    have hle := hmax ψ (Finset.mem_univ ψ)
    change (a H₀ + χ H₀).re ≤ (χ H₀).re at hle
    rw [Complex.add_re] at hle
    linarith
  have hpP : (positiveRootSubalgebra h H₀).toSubmodule ≤ P := by
    change (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H₀).re),
      rootSpace h (a : h → ℂ)).toSubmodule ≤ P
    rw [LieSubmodule.iSup_toSubmodule]
    apply iSup_le
    intro a
    rw [LieSubmodule.iSup_toSubmodule]
    exact iSup_le fun ha X hX ↦ hkill a ha X hX
  refine ⟨χ.toLinear, v, hv, hvWeight, ?_⟩
  exact fun X hX ↦ hpP hX

end Langlands.RealCoveringGroups
end

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [HasCentralRadical F L]
  (a : LieSubalgebra F L) [a.IsCartanSubalgebra] [IsTriangularizable F a L]

local notation "D" => derivedSeries F L 1
local notation "b" => a.comap (derivedSeries F L 1).incl

local instance reductiveDerivedCartanIsCartan :
    (a.comap (derivedSeries F L 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries a

local instance reductiveDerivedCartanTriangularizable :
    IsTriangularizable F b D := isTriangularizable_comap_ideal a D

local instance reductiveDerivedCartanKilling : IsKilling F D := isKilling_derivedSeries

/-- Restriction to the actual derived Cartan bijects the original roots.
-/
theorem exists_rootEquiv_derivedCartan_of_hasCentralRadical :
    ∃ q : a.root ≃ (a.comap (derivedSeries F L 1).incl).root,
      ∀ (i : a.root) (x : a.comap (derivedSeries F L 1).incl),
        (q i).1 x = i.1 ⟨x.1.1, x.2⟩ := by
  classical
  let Z := (center F L).toSubmodule
  have hDZ : IsCompl (D).toSubmodule Z :=
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries (K := F) (L := L))).symm
  let p := (D).toSubmodule.projectionOnto Z hDZ
  have hpZ (z : L) (hz : z ∈ center F L) : p z = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff hDZ).2 hz
  have hpD (d : ↥D) : p (d : L) = d := Submodule.projectionOnto_apply_left hDZ d
  have hsplit (h : a) := exists_mem_center_add_mem_cartan_comap a D
    (center_sup_derived_toSubmodule (K := F) (L := L)) h
  have hpa (h : a) : (p h : L) ∈ a := by
    obtain ⟨z, hz, d, hd, hh⟩ := hsplit h
    rw [hh, map_add, hpZ z hz, hpD d, zero_add]
    exact hd
  let π (h : a) : ↥b := ⟨p h, hpa h⟩
  have hπ (x : ↥b) : π ⟨x.1.1, x.2⟩ = x := Subtype.ext (hpD x.1)
  let q (i : a.root) := (exists_root_comap_derivedSeries a i).choose
  have hq (i : a.root) (x : ↥b) : (q i).1 x = i.1 ⟨x.1.1, x.2⟩ :=
    (exists_root_comap_derivedSeries a i).choose_spec x
  refine ⟨Equiv.ofBijective q ⟨?_, ?_⟩, hq⟩
  · intro i j hij
    apply Subtype.ext
    apply Weight.ext
    intro h
    obtain ⟨z, hz, d, hd, hh⟩ := hsplit h
    let za : a := ⟨z, center_le_of_isCartanSubalgebra a hz⟩
    let da : a := ⟨d, hd⟩
    have hzd : h = za + da := Subtype.ext hh
    have hdij : i.1 da = j.1 da :=
      (hq i ⟨d, hd⟩).symm.trans ((congrArg (fun k : (b).root ↦ k.1 ⟨d, hd⟩) hij).trans (hq j ⟨d, hd⟩))
    change (i.1 : a →ₗ[F] F) h = (j.1 : a →ₗ[F] F) h
    rw [hzd, map_add, map_add]
    simp only [Weight.toLinear_apply, root_apply_center_eq_zero a i za hz,
      root_apply_center_eq_zero a j za hz, zero_add, hdij]
  · intro j
    let : IsTriangularizable F b D := isTriangularizable_comap_ideal a D
    let ψ : a → F := fun h ↦ j.1 (π h)
    obtain ⟨x, hx, hbr⟩ := exists_forall_lie_eq_smul F b D j.1
    have hxL : (x : L) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    have hxψ : (x : L) ∈ weightSpace L ψ := by
      apply (mem_weightSpace ψ (x : L)).2
      intro h
      obtain ⟨z, hz, d, hd, hh⟩ := hsplit h
      have hπh : π h = ⟨d, hd⟩ := by
        apply Subtype.ext
        change p (h : L) = d
        rw [hh, map_add, hpZ z hz, hpD d, zero_add]
      have hz' : ⁅z, (x : L)⁆ = 0 := by
        rw [← lie_skew, (mem_maxTrivSubmodule F L L z).mp hz (x : L), neg_zero]
      change ⁅(h : L), (x : L)⁆ = j.1 (π h) • (x : L)
      rw [hh, add_lie, hz', zero_add, hπh]
      exact congrArg Subtype.val (hbr ⟨d, hd⟩)
    have hψspace : genWeightSpace L ψ ≠ ⊥ := by
      intro heq
      have hx' := weightSpace_le_genWeightSpace (M := L) ψ hxψ
      exact hxL (by simpa only [heq, LieSubmodule.mem_bot] using hx')
    let w : Weight F a L := ⟨ψ, hψspace⟩
    have hw : w.IsNonZero := by
      intro hz
      apply (b).isNonZero_coe_root j
      funext y
      have hy := congrFun hz ⟨y.1.1, y.2⟩
      change j.1 (π ⟨y.1.1, y.2⟩) = 0 at hy
      change j.1 y = 0
      simpa only [hπ] using hy
    let i : a.root := ⟨w, by simpa only [LieSubalgebra.root, Finset.mem_filter,
      Finset.mem_univ, true_and] using hw⟩
    refine ⟨i, Subtype.ext (Weight.ext fun y ↦ ?_)⟩
    rw [hq i y]
    change j.1 (π ⟨y.1.1, y.2⟩) = j.1 y
    rw [hπ]

end Langlands.RealCoveringGroups
end
