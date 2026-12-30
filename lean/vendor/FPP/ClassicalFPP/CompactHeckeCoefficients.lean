import ClassicalFPP.CompactHeckeCross
import TauCeti.Algebra.HopfAlgebra.TensorShear
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section

open WithConv
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

variable {C : Type*} [CommRing C] [HopfAlgebra ℂ C]
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)

private def contractLeft (f : C⋆) : C ⊗[ℂ] C →ₗ[ℂ] C :=
  (TensorProduct.lid ℂ C).toLinearMap.comp (f.ofConv.rTensor C)

@[simp] private theorem contractLeft_tmul (f : C⋆) (x y : C) :
    contractLeft f (x ⊗ₜ[ℂ] y) = f x • y := by simp [contractLeft]

/-- The left contraction of comultiplication by a convolution functional. -/
abbrev translate (f : C⋆) : C →ₗ[ℂ] C :=
  (contractLeft f).comp Coalgebra.comul

/-- Evaluation of a contracted comultiplication is convolution. -/
theorem eval_translate (f g : C⋆) (x : C) : g (translate f x) = (f * g) x := by
  rw [LinearMap.convMul_apply]
  have h : g.ofConv.comp (contractLeft f) =
      (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map f.ofConv g.ofConv) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, contractLeft_tmul, map_smul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, smul_eq_mul]
  exact LinearMap.congr_fun h (Coalgebra.comul x)

theorem counit_translate (f : C⋆) (x : C) :
    Coalgebra.counit (R := ℂ) (translate f x) = f x := by
  have h (z : C ⊗[ℂ] C) :
      Coalgebra.counit (R := ℂ) (contractLeft f z) =
        f (TensorProduct.rid ℂ C ((Coalgebra.counit (R := ℂ)).lTensor C z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x y => simp [smul_eq_mul, mul_comm]
  change Coalgebra.counit (R := ℂ) (contractLeft f (Coalgebra.comul x)) = f x
  rw [h, Coalgebra.lTensor_counit_comul]
  simp

private theorem contractLeft_mul_tmul (f : C⋆) (t : C ⊗[ℂ] C) (a b : C) :
    contractLeft f ((a ⊗ₜ[ℂ] b) * t) = b * contractLeft (multiplyCoefficient f a) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [mul_add, map_add, ht, hu]
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, contractLeft_tmul, contractLeft_tmul,
      multiplyCoefficient_apply, mul_smul_comm]

/-- Changing a density by a regular coefficient transforms its contraction by the antipode. -/
theorem translate_mul_coefficient (f : C⋆) {ι : Type*} {a : C}
    (r : Coalgebra.Repr ℂ a ι) (x : C) :
    translate (multiplyCoefficient f a) x =
      ∑ i ∈ r.index, HopfAlgebra.antipode ℂ (r.right i) * translate f (r.left i * x) := by
  let T := TauCeti.HopfAlgebra.tensorShearMulLeftInvRight (R := ℂ) (H := C)
  have h (y z : C) : Coalgebra.comul (R := ℂ) y * Coalgebra.comul (R := ℂ) z =
      Coalgebra.comul (R := ℂ) (y * z) := (map_mul (Bialgebra.comulAlgHom ℂ C) y z).symm
  have h1 : multiplyCoefficient f 1 = f := by
    apply WithConv.ext
    exact LinearMap.ext fun b ↦ by simp only [multiplyCoefficient_apply, one_mul]
  calc
    _ = contractLeft f (T (Coalgebra.comul a) * Coalgebra.comul x) := by
      rw [show T (Coalgebra.comul a) = a ⊗ₜ[ℂ] (1 : C) from
        TauCeti.HopfAlgebra.tensorShearMulLeftInvRight_comul a, contractLeft_mul_tmul, one_mul]
      rfl
    _ = ∑ i ∈ r.index, contractLeft f (T (r.left i ⊗ₜ[ℂ] r.right i) * Coalgebra.comul x) := by
      rw [← r.eq, map_sum, Finset.sum_mul, map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show T (r.left i ⊗ₜ[ℂ] r.right i) =
          Coalgebra.comul (R := ℂ) (r.left i) * (1 ⊗ₜ[ℂ] HopfAlgebra.antipode ℂ (r.right i)) from
        TauCeti.HopfAlgebra.tensorShearMulLeftInvRight_tmul _ _,
        mul_right_comm, h, mul_comm (Coalgebra.comul (R := ℂ) (r.left i * x)),
        contractLeft_mul_tmul, h1]
      rfl

variable {ι : Type*} [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))

omit [DecidableEq ι] in
theorem translate_on_summand (i : ι) (f : C⋆) (x : C) (hx : x ∈ D i) :
    translate f x ∈ D i ∧ ((∀ y ∈ D i, f y = 0) → translate f x = 0) := by
  obtain ⟨z, he⟩ := (D i).comul_mem hx
  change contractLeft f (Coalgebra.comul x) ∈ D i ∧
    ((∀ y ∈ D i, f y = 0) → contractLeft f (Coalgebra.comul x) = 0)
  have e (t : (D i).carrier ⊗[ℂ] (D i).carrier) :
      contractLeft f (TensorProduct.map (D i).carrier.subtype (D i).carrier.subtype t) =
        (D i).carrier.subtype ((TensorProduct.lid ℂ (D i).carrier)
          ((f.ofConv.comp (D i).carrier.subtype).rTensor (D i).carrier t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul y w => simp
  rw [← he, e]
  refine ⟨Subtype.property _, fun h ↦ ?_⟩
  have hf : f.ofConv.comp (D i).carrier.subtype = 0 := LinearMap.ext fun y ↦ h y y.property
  simp only [hf, LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero]

include hD in
private theorem translate_mem_sup (s : Finset ι) (f : C⋆) (hf : SupportedOn D s f) (x : C) :
    translate f x ∈ s.sup (fun i ↦ (D i).toSubmodule) := by
  have h :
      (⨆ i, (D i).toSubmodule) ≤ (s.sup (fun i ↦ (D i).toSubmodule)).comap (translate f) := by
    refine iSup_le fun i y hy ↦ ?_
    change translate f y ∈ s.sup (fun i ↦ (D i).toSubmodule)
    obtain ⟨hm, hz⟩ := translate_on_summand D i f y hy
    by_cases hi : i ∈ s
    · exact (Finset.le_sup (f := fun j ↦ (D j).toSubmodule) hi) hm
    · rw [hz (hf i hi)]
      exact Submodule.zero_mem _
  apply h
  rw [hD.submodule_iSup_eq_top]
  trivial

private theorem localUnit_fixes_finite (W : Submodule ℂ C) (hW : W.FG) :
    ∃ s : Finset ι, ∀ x ∈ W, comoduleAction C (localUnit D hD s : C⋆) x = x := by
  classical
  obtain ⟨t, ht⟩ := hW
  choose S hS using fun x : C ↦ exists_localUnit_action D hD x
  let s := t.biUnion S
  let A := comoduleAction C (localUnit D hD s : C⋆)
  refine ⟨s, fun x hx ↦ ?_⟩
  have hle : W ≤ LinearMap.ker (A - LinearMap.id) := by
    rw [← ht]
    refine Submodule.span_le.mpr fun y hy ↦ ?_
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      (hS y s (fun i hi ↦ Finset.mem_biUnion.mpr ⟨y, hy, hi⟩)))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hx))

private theorem localUnit_kills_summand (s : Finset ι) (i : ι) (hi : i ∉ s) {x : C} (hx : x ∈ D i) :
    comoduleAction C (localUnit D hD s : C⋆) x = 0 := by
  obtain ⟨t, e⟩ := (D i).comul_mem hx
  change LinearMap.tensorComponent (localUnit D hD s : C⋆).ofConv (Coalgebra.comul x) = 0
  rw [← e, LinearMap.tensorComponent_map]
  have h : (localUnit D hD s : C⋆).ofConv.comp (D i).carrier.subtype = 0 :=
    LinearMap.ext fun y ↦ (localUnit_apply D hD s i y y.property).trans (if_neg hi)
  simp only [h, map_zero, LinearMap.zero_apply]

include hD in
private theorem mem_algebra_of_finiteTranslate (g : C⋆) (W : Submodule ℂ C) (hW : W.FG)
    (h : ∀ x, translate g x ∈ W) : g ∈ algebra D := by
  obtain ⟨t, ht⟩ := localUnit_fixes_finite D hD W hW
  refine ⟨t, fun i hi x hx ↦ ?_⟩
  have hx' := (translate_on_summand D i g x hx).1
  have e := (ht (translate g x) (h x)).symm.trans (localUnit_kills_summand D hD t i hi hx')
  rw [← counit_translate g x, e, map_zero]

include hD in
/-- The compact Hecke algebra consists intrinsically of the functionals
whose left contractions of comultiplication have finite rank. -/
theorem mem_algebra_iff_finiteTranslate (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule) (f : C⋆) :
    f ∈ algebra D ↔ ∃ W : Submodule ℂ C, W.FG ∧ ∀ x, translate f x ∈ W := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.sup (fun i ↦ (D i).toSubmodule),
      Submodule.fg_finset_sup s _ fun i _ ↦ (Submodule.fg_iff_finiteDimensional _).mpr (hfin i),
      translate_mem_sup D hD s f hs⟩
  · rintro ⟨W, hW, hw⟩
    exact mem_algebra_of_finiteTranslate D hD f W hW hw

include hD in
/-- Two decompositions into finite-dimensional subcoalgebras give the same compact Hecke algebra. -/
theorem algebra_eq_of_decomposition (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    {κ : Type*} [DecidableEq κ] (E : κ → TauCeti.Subcoalgebra ℂ C)
    (hE : DirectSum.IsInternal (fun j ↦ (E j).toSubmodule))
    (hfinE : ∀ j, FiniteDimensional ℂ (E j).toSubmodule) : algebra D = algebra E := by
  apply SetLike.ext
  intro f
  exact (mem_algebra_iff_finiteTranslate D hD hfin f).trans
    (mem_algebra_iff_finiteTranslate E hE hfinE f).symm

include hD in
/-- Multiplication by a coordinate coefficient preserves the compact Hecke algebra. -/
theorem multiplyCoefficient_mem (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    (a : C) (f : algebra D) : multiplyCoefficient (f : C⋆) a ∈ algebra D := by
  classical
  obtain ⟨s, hs⟩ := f.property
  let E := s.sup (fun i ↦ (D i).toSubmodule)
  let r := Coalgebra.Repr.arbitrary ℂ a
  let U i := E.map (LinearMap.mul ℂ C (HopfAlgebra.antipode ℂ (r.right i)))
  let W := r.index.sup U
  have hE : E.FG := Submodule.fg_finset_sup s _ fun i _ ↦ (Submodule.fg_iff_finiteDimensional _).mpr (hfin i)
  have hW : W.FG := Submodule.fg_finset_sup r.index U fun i _ ↦ hE.map _
  let g := multiplyCoefficient (f : C⋆) a
  have h (x : C) : translate g x ∈ W := by
    rw [translate_mul_coefficient _ r]
    apply Submodule.sum_mem
    intro i hi
    exact (Finset.le_sup (f := U) hi)
      (Submodule.mem_map_of_mem (translate_mem_sup D hD s f hs (r.left i * x)))
  exact mem_algebra_of_finiteTranslate D hD g W hW h

/-- Comultiplication of a coefficient determines its action on convolution products. -/
theorem multiplyCoefficient_mul (f g : C⋆) {κ : Type*} {a : C}
    (r : Coalgebra.Repr ℂ a κ) :
    multiplyCoefficient (f * g) a =
      ∑ i ∈ r.index, multiplyCoefficient f (r.left i) * multiplyCoefficient g (r.right i) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  let p := Coalgebra.Repr.arbitrary ℂ x
  change (multiplyCoefficient (f * g) a) x =
    (∑ i ∈ r.index, multiplyCoefficient f (r.left i) * multiplyCoefficient g (r.right i)) x
  rw [multiplyCoefficient_apply, (r.mul p).convMul_apply]
  change _ = (∑ i ∈ r.index, multiplyCoefficient f (r.left i) * multiplyCoefficient g (r.right i)).ofConv x
  simp only [ofConv_sum, LinearMap.sum_apply, Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left,
    Coalgebra.Repr.mul_right, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [p.convMul_apply]
  simp only [multiplyCoefficient_apply]

end ClassicalFPP.CompactHecke

