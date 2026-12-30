import ClassicalFPP.CompactHeckeIntegral
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.Convolution

noncomputable section

open WithConv
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

private theorem dualTensorHom_injective {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] :
    Function.Injective (dualTensorHom ℂ M N) := by
  intro s t h
  apply tensor_eq_of_components
  intro f
  apply LinearMap.ext
  intro v
  let L : Module.Dual ℂ M ⊗[ℂ] N →ₗ[ℂ] ℂ :=
    (LinearMap.applyₗ (R := ℂ) v).comp (LinearMap.tensorComponent f)
  let R : Module.Dual ℂ M ⊗[ℂ] N →ₗ[ℂ] ℂ :=
    f.comp ((LinearMap.applyₗ (R := ℂ) v).comp (dualTensorHom ℂ M N))
  have hLR : L = R := by
    apply TensorProduct.ext'
    intro a b
    change (LinearMap.tensorComponent f (a ⊗ₜ[ℂ] b)) v =
      f (dualTensorHom ℂ M N (a ⊗ₜ[ℂ] b) v)
    simp only [LinearMap.tensorComponent_tmul, LinearMap.smul_apply, dualTensorHom_apply,
      map_smul, smul_eq_mul, mul_comm]
  change L s = L t
  rw [hLR]
  exact congrArg (fun a : M →ₗ[ℂ] N ↦ f (a v)) h

variable {C : Type*} [CommRing C] [HopfAlgebra ℂ C]

local notation "S" => HopfAlgebra.antipode ℂ (A := C)
local notation "cε" => (Coalgebra.counit (R := ℂ) : C →ₗ[ℂ] ℂ)
local notation "cδ" => (Coalgebra.comul (R := ℂ) : C →ₗ[ℂ] C ⊗[ℂ] C)

private theorem antipode_sq (a : C) : S (S a) = a :=
  congrArg (fun f : WithConv (C →ₐ[ℂ] C) ↦ f.ofConv a)
    (inv_inv (toConv (AlgHom.id ℂ C)))

/-- The antipode reverses the two factors of comultiplication. -/
theorem comul_antipode (a : C) :
    cδ (S a) = TensorProduct.map S S (TensorProduct.comm ℂ C C (cδ a)) := by
  let L : WithConv (C →ₐ[ℂ] C ⊗[ℂ] C) := toConv Algebra.TensorProduct.includeLeft
  let R : WithConv (C →ₐ[ℂ] C ⊗[ℂ] C) := toConv Algebra.TensorProduct.includeRight
  have mul_eval (f g : WithConv (C →ₐ[ℂ] C ⊗[ℂ] C)) {x : C}
      (r : Coalgebra.Repr ℂ x (C × C)) :
      (f * g).ofConv x = ∑ i ∈ r.index, f.ofConv (r.left i) * g.ofConv (r.right i) := by
    change (toConv (f * g).ofConv.toLinearMap : WithConv (C →ₗ[ℂ] C ⊗[ℂ] C)) x = _
    rw [AlgHom.toLinearMap_convMul, r.convMul_apply]
    rfl
  have h : L * R = toConv (Bialgebra.comulAlgHom ℂ C) := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    let r := Coalgebra.Repr.arbitrary ℂ x
    rw [mul_eval L R r]
    change (∑ i ∈ r.index, (r.left i ⊗ₜ[ℂ] (1 : C)) *
      ((1 : C) ⊗ₜ[ℂ] r.right i)) = cδ x
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using r.eq
  have z := congrArg (fun f : WithConv (C →ₐ[ℂ] C ⊗[ℂ] C) ↦ f.ofConv a)
    ((congrArg Inv.inv h).symm.trans (mul_inv_rev L R))
  let r := Coalgebra.Repr.arbitrary ℂ a
  change cδ (S a) = (R⁻¹ * L⁻¹).ofConv a at z
  rw [z, mul_eval R⁻¹ L⁻¹ r, ← r.eq]
  simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul]
  apply Finset.sum_congr rfl
  intro i _
  change ((1 : C) ⊗ₜ[ℂ] S (r.left i)) * (S (r.right i) ⊗ₜ[ℂ] (1 : C)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

variable (l0 : WithConv (C →ₗ[ℂ] ℂ)) (hL : IsRightIntegral l0)

include hL in
private theorem translate_integral (x : C) : translate l0 x = l0 x • (1 : C) := by
  by_contra h
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr h)
  have hg := congrArg (fun q : WithConv (C →ₗ[ℂ] ℂ) ↦ q x) (hL (toConv f))
  have he : f (translate l0 x) = f (l0 x • (1 : C)) := by
    rw [eval_translate l0 (toConv f), map_smul]
    exact hg.trans (mul_comm _ _)
  exact hf (by rw [map_sub, he, sub_self])

/-- The linear pairing of a coordinate with an arbitrary test coordinate via the integral. -/
def densityPairing : C →ₗ[ℂ] Module.Dual ℂ C :=
  (WithConv.linearEquiv ℂ _).toLinearMap.comp (multiplyCoefficient l0)

@[simp] theorem densityPairing_apply (a x : C) : densityPairing l0 a x = l0 (a * x) := rfl

local notation "D₀" => densityPairing l0

include hL in
private theorem translate_density (a : C) :
    dualTensorHom ℂ C C (TensorProduct.map D₀ S (cδ a)) =
      translate (multiplyCoefficient l0 a) := by
  apply LinearMap.ext
  intro x
  let r := Coalgebra.Repr.arbitrary ℂ a
  rw [show cδ a = ∑ i ∈ r.index, r.left i ⊗ₜ[ℂ] r.right i from r.eq.symm]
  simp only [map_sum, LinearMap.sum_apply, TensorProduct.map_tmul,
    dualTensorHom_apply, densityPairing_apply,
    translate_mul_coefficient l0 r x, translate_integral l0 hL, mul_smul_comm, mul_one]

include hL in
/-- Right convolution on densities is contraction by the functional pulled back along the antipode. -/
theorem multiplyCoefficient_convolution (a : C) (f : WithConv (C →ₗ[ℂ] ℂ)) :
    multiplyCoefficient l0 a * f =
      multiplyCoefficient l0 (LinearMap.tensorComponent (f.ofConv.comp S) (cδ a)) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  change (multiplyCoefficient l0 a * f) x =
    (D₀ (LinearMap.tensorComponent (f.ofConv.comp S) (cδ a))) x
  rw [← eval_translate, ← LinearMap.congr_fun (translate_density l0 hL a) x]
  let r := Coalgebra.Repr.arbitrary ℂ a
  rw [← r.eq]
  simp only [map_sum, TensorProduct.map_tmul, dualTensorHom_apply, densityPairing_apply,
    LinearMap.tensorComponent_tmul, LinearMap.comp_apply, map_smul, smul_eq_mul, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _


include hL in
private theorem density_tensor_zero {a : C} (ha : D₀ a = 0) :
    TensorProduct.map D₀ S (cδ a) = 0 := by
  apply dualTensorHom_injective
  rw [translate_density l0 hL, map_zero]
  have h : multiplyCoefficient l0 a = 0 :=
    (WithConv.linearEquiv ℂ (C →ₗ[ℂ] ℂ)).injective (by
      rw [map_zero]
      exact ha)
  rw [h]
  ext x
  change TensorProduct.lid ℂ C (((0 : C →ₗ[ℂ] ℂ).rTensor C) (cδ x)) = 0
  simp

variable (h₁ : l0 (1 : C) = 1)

include hL h₁ in
private theorem counit_eq_zero_of_density {a : C} (ha : D₀ a = 0) : cε a = 0 := by
  have h : (contractLeft ℂ C).comp (TensorProduct.map D₀ S) =
      (l0).ofConv.comp ((LinearMap.mul' ℂ C).comp ((S).lTensor C)) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, contractLeft_apply,
      densityPairing_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
  have e := LinearMap.congr_fun h (cδ a)
  simp only [LinearMap.comp_apply, density_tensor_zero l0 hL ha, map_zero,
    HopfAlgebra.mul_antipode_lTensor_comul_apply] at e
  exact (show (l0).ofConv ((Algebra.linearMap ℂ C) (cε a)) = cε a from by
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul, h₁, smul_eq_mul, mul_one]) ▸ e.symm

include hL h₁ in
theorem densityPairing_ker : LinearMap.ker D₀ = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  apply (injective_iff_map_eq_zero D₀).mpr
  intro a ha
  have h0 : TensorProduct.map D₀ (LinearMap.id : C →ₗ[ℂ] C) (cδ a) = 0 := by
    have hS : (S).comp S = (LinearMap.id : C →ₗ[ℂ] C) := LinearMap.ext antipode_sq
    have h := congrArg (TensorProduct.map (LinearMap.id : Module.Dual ℂ C →ₗ[ℂ] Module.Dual ℂ C) S)
      (density_tensor_zero l0 hL ha)
    simpa only [TensorProduct.map_map, LinearMap.id_comp, hS, map_zero] using h
  by_contra hz
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hz
  let v := LinearMap.tensorComponent f (cδ a)
  have hv : D₀ v = 0 := by
    have h := congrArg (LinearMap.tensorComponent f) h0
    simpa only [LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero] using h
  have he := counit_eq_zero_of_density l0 hL h₁ hv
  have hcε : cε v = f a := by
    change ((cε).comp (LinearMap.tensorComponent f)) (cδ a) = _
    rw [LinearMap.comp_tensorComponent, LinearMap.comp_apply, LinearMap.comp_apply,
      Coalgebra.rTensor_counit_comul]
    change f ((TensorProduct.lid ℂ C) (1 ⊗ₜ[ℂ] a)) = f a
    rw [TensorProduct.lid_tmul, one_smul]
  exact hf (hcε.symm.trans he)

variable {ι : Type*} [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))

omit [DecidableEq ι] in
include hL in
private theorem translate_density_mem {i : ι} {a : C} (ha : a ∈ D i) (y : C) :
    translate (multiplyCoefficient l0 (S a)) y ∈ D i := by
  obtain ⟨z, hz⟩ := (D i).comul_mem ha
  rw [← LinearMap.congr_fun (translate_density l0 hL (S a)) y, comul_antipode, ← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw =>
    simp only [map_add, LinearMap.add_apply]
    exact Submodule.add_mem (D i).toSubmodule hz hw
  | tmul x z =>
    simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul, dualTensorHom_apply, antipode_sq]
    exact Submodule.smul_mem (D i).toSubmodule _ x.property

include hD hL in
private theorem density_supported {i : ι} {a : C} (ha : a ∈ D i) :
    SupportedOn D {i} (multiplyCoefficient l0 (S a)) := by
  intro j hj y hy
  have hij : i ≠ j := fun e ↦ hj (Finset.mem_singleton.mpr e.symm)
  have h := hD.submodule_iSupIndep.pairwiseDisjoint hij
  have hz := Submodule.disjoint_def.mp h _
    (translate_density_mem l0 hL D ha y)
    (translate_on_summand D j (multiplyCoefficient l0 (S a)) y hy).1
  rw [← counit_translate, hz, map_zero]

include hL h₁ hD in
private theorem exists_density_on_summand (i : ι) [FiniteDimensional ℂ (D i).toSubmodule]
    (f : WithConv (C →ₗ[ℂ] ℂ)) :
    ∃ a : (D i).toSubmodule, ∀ y : (D i).toSubmodule, densityPairing l0 (S a) y = f y := by
  let d : (D i).toSubmodule →ₗ[ℂ] Module.Dual ℂ (D i).toSubmodule :=
    (D i).toSubmodule.subtype.dualMap.comp ((D₀).comp ((S).comp (D i).toSubmodule.subtype))
  have hinj : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).mpr
    intro a ha
    have he : multiplyCoefficient l0 (S a) = 0 := by
      apply ext_on_summands D hD
      intro j y hy
      by_cases hji : j = i
      · subst j
        exact LinearMap.congr_fun ha ⟨y, hy⟩
      · have hh := density_supported l0 hL D hD a.property j
          (fun h ↦ hji (Finset.mem_singleton.mp h)) y hy
        simpa only [WithConv.ofConv_zero, LinearMap.zero_apply] using hh
    have h0 : densityPairing l0 (S a) = 0 := by
      change (WithConv.linearEquiv ℂ _).toLinearMap (multiplyCoefficient l0 (S a)) = 0
      rw [he, map_zero]
    have h1 := (injective_iff_map_eq_zero (D₀)).mp
      (LinearMap.ker_eq_bot.mp (densityPairing_ker l0 hL h₁)) _ h0
    apply Subtype.ext
    change (a : C) = 0
    simpa only [antipode_sq, map_zero] using congrArg (S) h1
  have hdim : Module.finrank ℂ (D i).toSubmodule =
      Module.finrank ℂ (Module.Dual ℂ (D i).toSubmodule) := Subspace.dual_finrank_eq.symm
  obtain ⟨a, ea⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    (f.ofConv.comp (D i).toSubmodule.subtype)
  exact ⟨a, fun y ↦ LinearMap.congr_fun ea y⟩

include hL h₁ hD in
/-- Every finite-support convolution functional is a density for a normalized integral. -/
theorem exists_density_of_finiteSupport (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    (f : algebra D) : ∃ a : C, multiplyCoefficient l0 a = f := by
  classical
  let (i : ι) : FiniteDimensional ℂ (D i).toSubmodule := hfin i
  obtain ⟨s, hs⟩ := f.property
  choose a ha using fun i ↦ exists_density_on_summand l0 hL h₁ D hD i f
  refine ⟨∑ i ∈ s, S (a i), ?_⟩
  apply ext_on_summands D hD
  intro j y hy
  let ev : C →ₗ[ℂ] ℂ := (LinearMap.applyₗ (R := ℂ) y).comp D₀
  change ev (∑ i ∈ s, S (a i)) = (f : WithConv (C →ₗ[ℂ] ℂ)) y
  rw [map_sum]
  have hz (i : ι) (hi : j ≠ i) : ev (S (a i)) = 0 :=
    density_supported l0 hL D hD (a i).property j (fun h ↦ hi (Finset.mem_singleton.mp h)) y hy
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single j (fun i _ hi ↦ hz i (Ne.symm hi)) (fun h ↦ (h hj).elim)]
    exact ha j ⟨y, hy⟩
  · rw [Finset.sum_eq_zero (fun i hi ↦ hz i fun h ↦ hj (h ▸ hi))]
    exact (hs j hj y hy).symm

include hL h₁ hD in
/-- The coordinate algebra and its compact Hecke algebra are linearly identified by an integral. -/
def densityEquiv (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    (hmem : l0 ∈ algebra D) : C ≃ₗ[ℂ] algebra D := by
  let f := (multiplyCoefficient l0).codRestrict (algebra D).toSubmodule
    (fun a ↦ multiplyCoefficient_mem D hD hfin a ⟨l0, hmem⟩)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b e
    apply LinearMap.ker_eq_bot.mp (densityPairing_ker l0 hL h₁)
    exact congrArg (fun x : algebra D ↦ (x : WithConv (C →ₗ[ℂ] ℂ)).ofConv) e
  · intro g
    obtain ⟨a, ha⟩ := exists_density_of_finiteSupport l0 hL h₁ D hD hfin g
    exact ⟨a, Subtype.ext ha⟩


set_option maxHeartbeats 800000 in
/-- The normalized identification uses the counit on the trivial coalgebra summand. -/
def normalizedDensityEquiv (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C)) : C ≃ₗ[ℂ] algebra D := by
  let e : algebra D := localUnit D hD {i₀}
  exact densityEquiv (e : WithConv (C →ₗ[ℂ] ℂ)) (integralAtTrivial_right D hD i₀ h₀)
    (integralAtTrivial_one D hD i₀ h₀) D hD hfin e.property

theorem normalizedDensityEquiv_apply (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C)) (a x : C) :
    (normalizedDensityEquiv D hD hfin i₀ h₀ a : WithConv (C →ₗ[ℂ] ℂ)) x =
      (localUnit D hD {i₀} : WithConv (C →ₗ[ℂ] ℂ)) (a * x) := rfl


end ClassicalFPP.CompactHecke

