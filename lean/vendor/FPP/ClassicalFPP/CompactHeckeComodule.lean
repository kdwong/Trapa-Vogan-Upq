import ClassicalFPP.CompactHeckeAction
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

open WithConv
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

/-- Contractions against all linear functionals on the second factor separate tensors. -/
theorem tensor_eq_of_components {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {x y : M ⊗[ℂ] N}
    (h : ∀ f : N →ₗ[ℂ] ℂ, LinearMap.tensorComponent f x = LinearMap.tensorComponent f y) :
    x = y := by
  let b := Module.Free.chooseBasis ℂ M
  let c := Module.Free.chooseBasis ℂ N
  apply (b.tensorProduct c).repr.injective
  ext ⟨i, j⟩
  have hc : (b.tensorProduct c).coord (i, j) =
      (b.coord i).comp (LinearMap.tensorComponent (c.coord j)) := by
    apply TensorProduct.ext'
    intro m n
    simp only [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      LinearMap.comp_apply, LinearMap.tensorComponent_tmul, map_smul, smul_eq_mul, mul_comm]
  change (b.tensorProduct c).coord (i, j) x = (b.tensorProduct c).coord (i, j) y
  rw [hc, LinearMap.comp_apply, LinearMap.comp_apply, h]

variable {C ι V : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]
    [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    (D : ι → TauCeti.Subcoalgebra ℂ C)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "A" => (algebra D : Type _)
local notation "e" => localUnit D hD
private abbrev summandTypes (i : ι) : Type _ := (D i).toSubmodule

local notation "Dᵥ" => (summandTypes D)

private abbrev coalgebraProjection (i : ι) : C →ₗ[ℂ] Dᵥ i :=
  (DirectSum.component ℂ ι Dᵥ i).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i ↦ (D i).toSubmodule)) hD).symm.toLinearMap

private theorem coalgebraProjection_apply (i j : ι) (x : Dᵥ j) :
    coalgebraProjection D hD i (x : C) = if h : j = i then h ▸ x else 0 := by
  let L := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i ↦ (D i).toSubmodule)) hD
  have hx : L (DirectSum.lof ℂ ι Dᵥ j x) = (x : C) := DirectSum.coeLinearMap_lof (fun i ↦ (D i).toSubmodule) j x
  change DirectSum.component ℂ ι Dᵥ i (L.symm x) = _
  rw [← hx, LinearEquiv.symm_apply_apply, DirectSum.component.of]

/-- The product of a full convolution functional with the local unit has finite support. -/
private def cut (s : Finset ι) (f : C⋆) : A :=
  ⟨f * (e s : C⋆), (e s).property.elim fun t ht ↦ ⟨t, ht.mul_left D f⟩⟩

private theorem cut_supported (s : Finset ι) (f : C⋆) : SupportedOn D s (cut D hD s f : C⋆) := by
  apply SupportedOn.mul_left
  intro i hi x hx
  rw [localUnit_apply D hD s i x hx, if_neg hi]

private theorem cut_apply (s : Finset ι) (f : C⋆) (i : ι) (x : Dᵥ i) :
    (cut D hD s f : C⋆) x = if i ∈ s then f x else 0 := by
  split_ifs with hi
  · have hε : ∀ y ∈ D i, (e s : C⋆) y = (1 : C⋆) y := fun y hy ↦ by
      rw [localUnit_apply D hD s i y hy, if_pos hi]
      rfl
    change (f * (e s : C⋆)) x = f x
    rw [← localUnit_comm D hD s f, mul_congr_on (D i) hε (fun _ _ ↦ rfl) x.property, one_mul]
  · exact cut_supported D hD s f i hi x x.property


private theorem cut_eventually_apply (x : C) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → ∀ f : C⋆, (cut D hD t f : C⋆) x = f x := by
  let E := fun i ↦ (D i).toSubmodule
  obtain ⟨x, rfl⟩ := hD.surjective x
  change ∃ s : Finset ι, ∀ t, s ⊆ t → ∀ f : C⋆,
    (cut D hD t f : C⋆) (DirectSum.coeLinearMap E x) = f (DirectSum.coeLinearMap E x)
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, fun _ _ _ ↦ by simp only [map_zero]⟩
  | of i x =>
    refine ⟨{i}, fun t ht f ↦ ?_⟩
    rw [DirectSum.coeLinearMap_of, cut_apply D hD t f i x, if_pos (ht (by simp))]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s ∪ t, fun u hu f ↦ by
      simp only [map_add, hs u (Finset.subset_union_left.trans hu) f,
        ht u (Finset.subset_union_right.trans hu) f]⟩

include hD in
/-- The finitely supported compact functionals separate tensors. -/
theorem tensor_eq_of_compact_components {M : Type*} [AddCommGroup M] [Module ℂ M]
    {x y : M ⊗[ℂ] C}
    (h : ∀ f : A, LinearMap.tensorComponent (f : C⋆).ofConv x =
      LinearMap.tensorComponent (f : C⋆).ofConv y) : x = y := by
  have hh (z : M ⊗[ℂ] C) : ∃ s : Finset ι, ∀ t, s ⊆ t → ∀ f : C⋆,
      LinearMap.tensorComponent (cut D hD t f : C⋆).ofConv z =
        LinearMap.tensorComponent f.ofConv z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun _ _ _ ↦ by simp only [map_zero]⟩
    | tmul v c =>
      obtain ⟨s, hs⟩ := cut_eventually_apply D hD c
      exact ⟨s, fun t ht f ↦ by simp only [LinearMap.tensorComponent_tmul, hs t ht f]⟩
    | add z w hz hw =>
      obtain ⟨s, hs⟩ := hz
      obtain ⟨t, ht⟩ := hw
      exact ⟨s ∪ t, fun u hu f ↦ by
        simp only [map_add, hs u (Finset.subset_union_left.trans hu) f,
          ht u (Finset.subset_union_right.trans hu) f]⟩
  obtain ⟨s, hs⟩ := hh x
  obtain ⟨t, ht⟩ := hh y
  apply tensor_eq_of_components
  intro f
  rw [← hs (s ∪ t) Finset.subset_union_left (toConv f),
    ← ht (s ∪ t) Finset.subset_union_right (toConv f)]
  exact h (cut D hD (s ∪ t) (toConv f))


private abbrev blockBasis (i : ι) :=
  letI := hfin i
  Module.finBasis ℂ (Dᵥ i)

private def coordinateFunctional (i : ι) (j : Fin (Module.finrank ℂ (Dᵥ i))) : A :=
  ⟨toConv (((blockBasis D hfin i).coord j).comp (coalgebraProjection D hD i)),
    ⟨{i}, fun k hk x hx ↦ by
      have hki : k ≠ i := fun h ↦ hk (Finset.mem_singleton.mpr h)
      change (blockBasis D hfin i).coord j (coalgebraProjection D hD i (⟨x, hx⟩ : Dᵥ k)) = 0
      rw [coalgebraProjection_apply, dif_neg hki, map_zero]⟩⟩

private def eval (x : C) : A →ₗ[ℂ] ℂ where
  toFun f := (f : C⋆) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem eval_block_same (i : ι) (j : Fin (Module.finrank ℂ (Dᵥ i))) (x : Dᵥ i) :
    eval D x (coordinateFunctional D hD hfin i j) = (blockBasis D hfin i).repr x j := by
  change (blockBasis D hfin i).coord j (coalgebraProjection D hD i x) = _
  rw [coalgebraProjection_apply, dif_pos rfl, Module.Basis.coord_apply]

private theorem eval_block_other (i k : ι) (h : k ≠ i) (j : Fin (Module.finrank ℂ (Dᵥ i))) (x : Dᵥ k) :
    eval D x (coordinateFunctional D hD hfin i j) = 0 := by
  change (blockBasis D hfin i).coord j (coalgebraProjection D hD i x) = 0
  rw [coalgebraProjection_apply, dif_neg h, map_zero]

private theorem cut_eq_sum (s : Finset ι) (f : C⋆) :
    cut D hD s f =
      ∑ i ∈ s, ∑ j, f (blockBasis D hfin i j : C) • coordinateFunctional D hD hfin i j := by
  apply Subtype.ext
  apply ext_on_summands D hD
  intro i x hx
  let y : Dᵥ i := ⟨x, hx⟩
  change eval D y (cut D hD s f) = eval D y _
  simp only [map_sum]
  have h0 (k : ι) (hki : k ≠ i) :
      ∑ j, eval D y (f (blockBasis D hfin k j : C) • coordinateFunctional D hD hfin k j) = 0 := by
    simp only [map_smul, eval_block_other D hD hfin k i (Ne.symm hki), smul_zero, Finset.sum_const_zero]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi (fun k _ hk ↦ h0 k hk)]
    change (cut D hD s f : C⋆) y = _
    rw [cut_apply, if_pos hi]
    let F : Dᵥ i →ₗ[ℂ] ℂ := f.ofConv.comp (D i).toSubmodule.subtype
    have hsum := congrArg F ((blockBasis D hfin i).sum_repr y)
    simpa only [F, map_sum, map_smul, eval_block_same, LinearMap.comp_apply, Submodule.subtype_apply,
      smul_eq_mul, mul_comm] using hsum.symm
  · rw [Finset.sum_eq_zero (fun k hk ↦ h0 k (fun eq ↦ hi (eq ▸ hk)))]
    exact cut_supported D hD s f i hi y y.property


private theorem cut_mul (s : Finset ι) (f g : C⋆) :
    cut D hD s (f * g) = cut D hD s f * cut D hD s g := by
  apply Subtype.ext
  apply ext_on_summands D hD
  intro i x hx
  by_cases hi : i ∈ s
  · exact (cut_apply D hD s (f * g) i ⟨x, hx⟩).trans
      ((if_pos hi).trans (mul_congr_on (D i)
        (fun y hy ↦ ((cut_apply D hD s f i ⟨y, hy⟩).trans (if_pos hi)).symm)
        (fun y hy ↦ ((cut_apply D hD s g i ⟨y, hy⟩).trans (if_pos hi)).symm) hx))
  · exact (cut_supported D hD s (f * g) i hi x hx).trans
      (((cut_supported D hD s f).mul_right D (cut D hD s g : C⋆) i hi x hx).symm)

variable (a : (algebra D : Type _) →ₙₐ[ℂ] Module.End ℂ V)
    (ha : ∀ (v : V), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t → a (localUnit D hD t) v = v)

private theorem cut_action_eq (f : C⋆) (v : V) (s t : Finset ι)
    (hs : a (e s) v = v) (ht : a (e t) v = v) :
    a (cut D hD s f) v = a (cut D hD t f) v := by
  have h : cut D hD s f * e t = cut D hD t f * e s := by
    apply Subtype.ext
    change (f * (e s : C⋆)) * (e t : C⋆) = (f * (e t : C⋆)) * (e s : C⋆)
    rw [mul_assoc, mul_assoc, localUnit_comm D hD s (e t : C⋆)]
  calc
    _ = a (cut D hD s f) (a (e t) v) := congrArg (a (cut D hD s f)) ht.symm
    _ = a (cut D hD s f * e t) v := by rw [map_mul, Module.End.mul_apply]
    _ = a (cut D hD t f * e s) v := congrArg (fun p : A ↦ a p v) h
    _ = a (cut D hD t f) v := by rw [map_mul, Module.End.mul_apply, hs]

include hfin ha in
private theorem exists_tensor (v : V) :
    ∃ z : V ⊗[ℂ] C, ∀ (f : C⋆) s, a (e s) v = v →
      LinearMap.tensorComponent f.ofConv z = a (cut D hD s f) v := by
  obtain ⟨t, ht⟩ := ha v
  refine ⟨∑ i ∈ t, ∑ j, a (coordinateFunctional D hD hfin i j) v ⊗ₜ[ℂ]
    (blockBasis D hfin i j : C), fun f s hs ↦ ?_⟩
  trans a (cut D hD t f) v
  · rw [cut_eq_sum D hD hfin]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.tensorComponent_tmul]
  · exact cut_action_eq D hD a f v t s (ht t Finset.Subset.rfl) hs

private abbrev tensorAt (v : V) : V ⊗[ℂ] C :=
  Classical.choose (exists_tensor D hD hfin a ha v)

private theorem component_tensorAt (f : C⋆) (v : V) (s : Finset ι)
    (hs : a (e s) v = v) :
    LinearMap.tensorComponent f.ofConv (tensorAt D hD hfin a ha v) = a (cut D hD s f) v :=
  Classical.choose_spec (exists_tensor D hD hfin a ha v) f s hs

private def coactionLinear : V →ₗ[ℂ] V ⊗[ℂ] C where
  toFun := tensorAt D hD hfin a ha
  map_add' v w := by
    obtain ⟨s, hs⟩ := ha v
    obtain ⟨t, ht⟩ := ha w
    have hv := hs (s ∪ t) Finset.subset_union_left
    have hw := ht (s ∪ t) Finset.subset_union_right
    have hvw : a (e (s ∪ t)) (v + w) = v + w := by rw [map_add, hv, hw]
    apply tensor_eq_of_components
    intro f
    exact (component_tensorAt D hD hfin a ha (toConv f) (v + w) (s ∪ t) hvw).trans (by
      rw [map_add, map_add, ← component_tensorAt D hD hfin a ha (toConv f) v (s ∪ t) hv,
        ← component_tensorAt D hD hfin a ha (toConv f) w (s ∪ t) hw])
  map_smul' k v := by
    obtain ⟨s, hs⟩ := ha v
    have hv := hs s Finset.Subset.rfl
    have hkv : a (e s) (k • v) = k • v := by rw [map_smul, hv]
    apply tensor_eq_of_components
    intro f
    exact (component_tensorAt D hD hfin a ha (toConv f) (k • v) s hkv).trans (by
      rw [RingHom.id_apply, map_smul, map_smul,
        ← component_tensorAt D hD hfin a ha (toConv f) v s hv])

local notation "z" => coactionLinear D hD hfin a ha

include ha in
private theorem component_coaction_mul (f g : C⋆) (v : V) :
    LinearMap.tensorComponent f.ofConv (z (LinearMap.tensorComponent g.ofConv (z v))) =
      LinearMap.tensorComponent (f * g).ofConv (z v) := by
  obtain ⟨s, hs⟩ := ha v
  have hv := hs s Finset.Subset.rfl
  have h₁ := component_tensorAt D hD hfin a ha g v s hv
  have h₂ : a (e s) (a (cut D hD s g) v) = a (cut D hD s g) v := by
    have hcut : e s * cut D hD s g = cut D hD s g :=
      Subtype.ext (localUnit_spec D hD s _ (cut_supported D hD s g)).1
    exact (LinearMap.congr_fun (map_mul a (e s) (cut D hD s g)) v).symm.trans
      (congrArg (fun p : A ↦ a p v) hcut)
  change LinearMap.tensorComponent f.ofConv
    (tensorAt D hD hfin a ha (LinearMap.tensorComponent g.ofConv (tensorAt D hD hfin a ha v))) =
      LinearMap.tensorComponent (f * g).ofConv (tensorAt D hD hfin a ha v)
  rw [h₁, component_tensorAt D hD hfin a ha f _ s h₂,
    component_tensorAt D hD hfin a ha (f * g) v s hv, cut_mul, map_mul, Module.End.mul_apply]

private theorem convolution_component (f g : C →ₗ[ℂ] ℂ) :
    (toConv f * toConv g).ofConv = (f.comp (LinearMap.tensorComponent g)).comp Coalgebra.comul := by
  have h : f.comp (LinearMap.tensorComponent g) =
      (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map f g) := by
    apply TensorProduct.ext'
    intro x y
    simp [smul_eq_mul, mul_comm]
  rw [LinearMap.convMul_def, ofConv_toConv, h]
  rfl

/-- The rational coaction associated with a locally unital compact Hecke module. -/
@[instance_reducible] def rationalCoaction : TauCeti.Comodule ℂ C V where
  coact := z
  coassoc := by
    apply LinearMap.ext
    intro v
    change TensorProduct.assoc ℂ V C C ((z).rTensor C (z v)) =
      (Coalgebra.comul : C →ₗ[ℂ] C ⊗[ℂ] C).lTensor V (z v)
    apply (TensorProduct.assoc ℂ V C C).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply tensor_eq_of_components
    intro g
    apply tensor_eq_of_components
    intro f
    have hp := LinearMap.congr_fun
      (LinearMap.tensorComponent_comp_tensorComponent (R := ℂ) (M := V) f g)
      ((TensorProduct.assoc ℂ V C C).symm ((Coalgebra.comul : C →ₗ[ℂ] C ⊗[ℂ] C).lTensor V (z v)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hp
    rw [hp]
    simp only [LinearMap.rTensor_def, LinearMap.lTensor_def, LinearMap.tensorComponent_map,
      LinearMap.comp_id, LinearMap.id_apply]
    simpa only [ofConv_toConv, convolution_component] using component_coaction_mul D hD hfin a ha
      (toConv f) (toConv g) v
  lTensor_counit_comp_coact := by
    apply LinearMap.ext
    intro v
    obtain ⟨s, hs⟩ := ha v
    have hv := hs s Finset.Subset.rfl
    have hc : cut D hD s 1 = e s := Subtype.ext (one_mul _)
    have h := component_tensorAt D hD hfin a ha 1 v s hv
    rw [hc, hv] at h
    apply (TensorProduct.rid ℂ V).injective
    change LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (tensorAt D hD hfin a ha v) =
      (TensorProduct.rid ℂ V) (v ⊗ₜ[ℂ] (1 : ℂ))
    rw [TensorProduct.rid_tmul, one_smul]
    simpa only [LinearMap.convOne_def, ofConv_toConv, Algebra.linearMap_self, LinearMap.id_comp] using h

/-- Every full convolution functional acts through its restriction to a local identity. -/
theorem rationalCoaction_component_of_fixed (f : C⋆) (k : A) (v : V) (s : Finset ι)
    (hs : a (e s) v = v) (hk : (k : C⋆) = f * (e s : C⋆)) :
    LinearMap.tensorComponent f.ofConv ((rationalCoaction D hD hfin a ha).coact v) = a k v := by
  have h : cut D hD s f = k := Subtype.ext hk.symm
  change LinearMap.tensorComponent f.ofConv (tensorAt D hD hfin a ha v) = a k v
  rw [component_tensorAt D hD hfin a ha f v s hs, h]


/-- The original Hecke action is recovered by contracting the rational coaction. -/
theorem rationalCoaction_component (f : A) (v : V) :
    LinearMap.tensorComponent (f : C⋆).ofConv ((rationalCoaction D hD hfin a ha).coact v) = a f v := by
  obtain ⟨s, hs⟩ := ha v
  have hv := hs s Finset.Subset.rfl
  have hc : cut D hD s (f : C⋆) = f * e s := rfl
  change LinearMap.tensorComponent (f : C⋆).ofConv (tensorAt D hD hfin a ha v) = a f v
  rw [component_tensorAt D hD hfin a ha _ v s hv, hc, map_mul, Module.End.mul_apply, hv]


variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : (algebra D : Type _) →ₙₐ[ℂ] Module.End ℂ W)
    (hb : ∀ (w : W), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t → b (localUnit D hD t) w = w)

/-- An intertwiner of compact Hecke actions intertwines the recovered coactions. -/
theorem rationalCoaction_natural (F : V →ₗ[ℂ] W)
    (hF : ∀ (f : A) (v : V), F (a f v) = b f (F v)) :
    (rationalCoaction D hD hfin b hb).coact.comp F =
      (TensorProduct.map F LinearMap.id).comp (rationalCoaction D hD hfin a ha).coact := by
  apply LinearMap.ext
  intro v
  obtain ⟨s, hs⟩ := ha v
  have hv := hs s Finset.Subset.rfl
  have hw : b (e s) (F v) = F v := (hF (e s) v).symm.trans (congrArg F hv)
  apply tensor_eq_of_components
  intro f
  simp only [LinearMap.comp_apply, LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact (component_tensorAt D hD hfin b hb (toConv f) (F v) s hw).trans
    ((hF (cut D hD s (toConv f)) v).symm.trans
      (congrArg F (component_tensorAt D hD hfin a ha (toConv f) v s hv).symm))


end ClassicalFPP.CompactHecke

