import ClassicalFPP.CompactHeckeIntegral
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.RationalPointSeparation
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Algebra.Module.Projective

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

variable {C V W : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (c : TauCeti.Comodule ℂ C V) (d : TauCeti.Comodule ℂ C W)

local notation "Points" => WithConv (C →ₐ[ℂ] ℂ)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)

private abbrev pointAction {T : Type*} [AddCommGroup T] [Module ℂ T] (p : Points)
    (cT : TauCeti.Comodule ℂ C T) : Module.End ℂ T := atPoint p.ofConv cT

private theorem pointAction_mul (p q : Points) (v : V) :
    pointAction (p * q) c v = pointAction p c (pointAction q c v) := by
  let _ := c
  have h := (comoduleAction (C := C) V).map_mul (toConv p.ofConv.toLinearMap) (toConv q.ofConv.toLinearMap)
  rw [← AlgHom.toLinearMap_convMul] at h
  exact LinearMap.congr_fun h v

private theorem pointAction_one (v : V) : pointAction (1 : Points) c v = v := by
  let _ := c
  have h := (comoduleAction (C := C) V).map_one
  rw [← AlgHom.toLinearMap_convOne] at h
  exact LinearMap.congr_fun h v

private def pointTranslation (p : Points) : C →ₗ[ℂ] C :=
  (LinearMap.tensorComponent p.ofConv.toLinearMap).comp
    ((TensorProduct.comm ℂ C C).toLinearMap.comp Coalgebra.comul)

private theorem functional_pointTranslation (p : Points) (f : C⋆) :
    f.ofConv.comp (pointTranslation p) = (toConv p.ofConv.toLinearMap * f).ofConv := by
  apply LinearMap.ext
  intro x
  change f.ofConv (LinearMap.tensorComponent p.ofConv.toLinearMap (TensorProduct.comm ℂ C C (Coalgebra.comul x))) = _
  rw [LinearMap.convMul_apply]
  generalize Coalgebra.comul (R := ℂ) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [TensorProduct.comm_tmul, LinearMap.tensorComponent_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, map_smul, smul_eq_mul]

private theorem point_pointTranslation (p q : Points) :
    q.ofConv.toLinearMap.comp (pointTranslation p) = (p * q).ofConv.toLinearMap := by
  rw [← WithConv.toConv_injective.eq_iff, AlgHom.toLinearMap_convMul]
  exact congrArg toConv (functional_pointTranslation p (toConv q.ofConv.toLinearMap))

/-- The coordinate tensor of the conjugation orbit of a linear map, evaluated at an argument. -/
private def conjugationOrbit (f : V →ₗ[ℂ] W) : V →ₗ[ℂ] W ⊗[ℂ] C :=
  (LinearMap.mul' ℂ C).lTensor W ∘ₗ (TensorProduct.assoc ℂ W C C).toLinearMap ∘ₗ
    TensorProduct.map (d.coact.comp f) (HopfAlgebra.antipode ℂ) ∘ₗ c.coact

private theorem conjugationOrbit_atPoint (p : Points) (f : V →ₗ[ℂ] W) (v : V) :
    LinearMap.tensorComponent p.ofConv.toLinearMap (conjugationOrbit c d f v) =
      pointAction p d (f (pointAction p⁻¹ c v)) := by
  change _ = pointAction p d (f (LinearMap.tensorComponent (p⁻¹).ofConv.toLinearMap (c.coact v)))
  simp only [conjugationOrbit, LinearMap.comp_apply]
  generalize c.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v a =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.tensorComponent_tmul, map_smul]
    change _ = (p⁻¹).ofConv.toLinearMap a • LinearMap.tensorComponent p.ofConv.toLinearMap (d.coact (f v))
    generalize d.coact (f v) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, smul_add, hx, hy]
    | tmul w b =>
      simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_mul, smul_smul]
      change (p.ofConv b * p.ofConv (HopfAlgebra.antipode ℂ a)) • w =
        (p.ofConv (HopfAlgebra.antipode ℂ a) * p.ofConv b) • w
      rw [mul_comm]

variable (hC : AlgebraicPointsSeparate C)

include hC in
private theorem conjugationOrbit_covariance (p : Points) (f : V →ₗ[ℂ] W) (v : V) :
    conjugationOrbit c d f (pointAction p c v) =
      TensorProduct.map (pointAction p d) (pointTranslation p⁻¹) (conjugationOrbit c d f v) := by
  apply tensor_eq_of_algebraicPoints hC
  intro q
  let r : Points := toConv q
  change LinearMap.tensorComponent r.ofConv.toLinearMap _ = LinearMap.tensorComponent r.ofConv.toLinearMap _
  rw [LinearMap.tensorComponent_map, point_pointTranslation, conjugationOrbit_atPoint, conjugationOrbit_atPoint,
    ← pointAction_mul d, ← pointAction_mul c]
  simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- The normalized integral applied to the conjugation orbit averages a linear map. -/
def averageLinearMap (cV : TauCeti.Comodule ℂ C V) (cW : TauCeti.Comodule ℂ C W) (l : C⋆)
    (f : V →ₗ[ℂ] W) : V →ₗ[ℂ] W :=
  (LinearMap.tensorComponent l.ofConv).comp (conjugationOrbit cV cW f)

theorem averageLinearMap_colinear (hC : AlgebraicPointsSeparate C) (integral : C⋆)
    (hIntegral : IsLeftIntegral integral) (f : V →ₗ[ℂ] W) :
    ((averageLinearMap c d integral f).rTensor C).comp c.coact = d.coact.comp (averageLinearMap c d integral f) := by
  apply colinear_of_algebraicPoints hC
  intro p v
  let r : Points := toConv p
  have h := congrArg (LinearMap.tensorComponent integral.ofConv) (conjugationOrbit_covariance c d hC r f v)
  rw [LinearMap.tensorComponent_map, functional_pointTranslation, hIntegral, AlgHom.toLinearMap_apply, map_one, one_smul] at h
  exact h

/-- Averaging preserves intertwining of two actions that are covariant for the
same rational action on their parameter space. -/
theorem averageLinearMap_intertwines {A : Type*} [AddCommGroup A] [Module ℂ A]
    (a : TauCeti.Comodule ℂ C A) (s : A →ₗ[ℂ] Module.End ℂ V) (t : A →ₗ[ℂ] Module.End ℂ W)
    (hs : ∀ (p : Points) x v, atPoint p.ofConv c (s x v) =
      s (atPoint p.ofConv a x) (atPoint p.ofConv c v))
    (ht : ∀ (p : Points) x w, atPoint p.ofConv d (t x w) =
      t (atPoint p.ofConv a x) (atPoint p.ofConv d w))
    (hC : AlgebraicPointsSeparate C) (integral : C⋆) (f : V →ₗ[ℂ] W)
    (hf : ∀ x v, f (s x v) = t x (f v)) (x : A) (v : V) :
    averageLinearMap c d integral f (s x v) = t x (averageLinearMap c d integral f v) := by
  have he : conjugationOrbit c d f (s x v) =
      TensorProduct.map (t x) LinearMap.id (conjugationOrbit c d f v) := by
    apply tensor_eq_of_algebraicPoints hC
    intro q
    let p : Points := toConv q
    change LinearMap.tensorComponent p.ofConv.toLinearMap _ =
      LinearMap.tensorComponent p.ofConv.toLinearMap _
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id, conjugationOrbit_atPoint,
      conjugationOrbit_atPoint, hs, hf, ht, ← pointAction_mul a, mul_inv_cancel,
      pointAction_one]
  have h := congrArg (LinearMap.tensorComponent integral.ofConv) he
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id] at h
  exact h

theorem averageLinearMap_intertwines_endomorphism
    (s : Module.End ℂ V) (t : Module.End ℂ W)
    (hs : ∀ (p : Points) v, atPoint p.ofConv c (s v) = s (atPoint p.ofConv c v))
    (ht : ∀ (p : Points) w, atPoint p.ofConv d (t w) = t (atPoint p.ofConv d w))
    (hC : AlgebraicPointsSeparate C) (integral : C⋆) (f : V →ₗ[ℂ] W)
    (hf : ∀ v, f (s v) = t (f v)) (v : V) :
    averageLinearMap c d integral f (s v) = t (averageLinearMap c d integral f v) := by
  have htrivial (p : Points) (a : ℂ) :
      atPoint p.ofConv (trivial : TauCeti.Comodule ℂ C ℂ) a = a := by
    change LinearMap.tensorComponent p.ofConv.toLinearMap (a ⊗ₜ[ℂ] (1 : C)) = a
    simp [LinearMap.tensorComponent_tmul]
  have h := averageLinearMap_intertwines c d
    (trivial : TauCeti.Comodule ℂ C ℂ) ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight s)
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight t)
    (fun p a v ↦ by simp [LinearMap.smulRight_apply, htrivial, hs p v])
    (fun p a w ↦ by simp [LinearMap.smulRight_apply, htrivial, ht p w])
    hC integral f (fun a v ↦ by simp [LinearMap.smulRight_apply, hf v]) (1 : ℂ) v
  simpa only [LinearMap.smulRight_apply, LinearMap.id_apply, one_smul] using h

/-- Averaging a linear lift of a colinear map through a colinear map preserves
the lifting equation when the integral is normalized. -/
theorem averageLinearMap_lift {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (e : TauCeti.Comodule ℂ C Z) (hC : AlgebraicPointsSeparate C)
    (integral : C⋆) (h₁ : integral (1 : C) = 1)
    (π : W →ₗ[ℂ] Z) (g : V →ₗ[ℂ] Z)
    (hπ : (π.rTensor C).comp d.coact = e.coact.comp π)
    (hg : (g.rTensor C).comp c.coact = e.coact.comp g)
    (f : V →ₗ[ℂ] W) (hf : π.comp f = g) :
    π.comp (averageLinearMap c d integral f) = g := by
  apply LinearMap.ext
  intro v
  have he : TensorProduct.map π LinearMap.id (conjugationOrbit c d f v) =
      g v ⊗ₜ[ℂ] (1 : C) := by
    apply tensor_eq_of_algebraicPoints hC
    intro q
    let p : Points := toConv q
    change LinearMap.tensorComponent p.ofConv.toLinearMap _ =
      LinearMap.tensorComponent p.ofConv.toLinearMap _
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id, conjugationOrbit_atPoint,
      ← atPoint_natural p.ofConv π hπ,
      show ∀ w, π (f w) = g w from LinearMap.congr_fun hf,
      ← atPoint_natural p⁻¹.ofConv g hg, ← pointAction_mul e, mul_inv_cancel, pointAction_one,
      LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  have h := congrArg (LinearMap.tensorComponent integral.ofConv) he
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.tensorComponent_tmul] at h
  change π (averageLinearMap c d integral f v) = integral (1 : C) • g v at h
  rw [h₁, one_smul] at h
  exact h

/-- A surjective comodule map splits over a Hopf algebra with a normalized left integral. -/
theorem exists_colinear_section (hC : AlgebraicPointsSeparate C) (integral : C⋆)
    (hIntegral : IsLeftIntegral integral) (h₁ : integral (1 : C) = 1)
    (F : V →ₗ[ℂ] W) (hF : (F.rTensor C).comp c.coact = d.coact.comp F) (hs : Function.Surjective F) :
    ∃ s : W →ₗ[ℂ] V, (s.rTensor C).comp d.coact = c.coact.comp s ∧ F.comp s = LinearMap.id := by
  obtain ⟨f, hf⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨averageLinearMap d c integral f, averageLinearMap_colinear d c hC integral hIntegral f, ?_⟩
  apply LinearMap.ext
  intro w
  have ht : TensorProduct.map F LinearMap.id (conjugationOrbit d c f w) = w ⊗ₜ[ℂ] (1 : C) := by
    apply tensor_eq_of_algebraicPoints hC
    intro p
    let r : Points := toConv p
    change LinearMap.tensorComponent r.ofConv.toLinearMap _ = _
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id, conjugationOrbit_atPoint,
      ← atPoint_natural r.ofConv F hF, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
    have h (z : W) : F (f z) = z := LinearMap.congr_fun hf z
    rw [h, ← pointAction_mul d, mul_inv_cancel, pointAction_one]
  have e := congrArg (LinearMap.tensorComponent integral.ofConv) ht
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.tensorComponent_tmul] at e
  change F (averageLinearMap d c integral f w) = integral (1 : C) • w at e
  rw [h₁, one_smul] at e
  exact e


/-- A comodule map has a colinear generalized inverse over a Hopf algebra
with a normalized left integral. -/
theorem exists_colinear_generalized_inverse (hC : AlgebraicPointsSeparate C) (integral : C⋆)
    (hIntegral : IsLeftIntegral integral) (h₁ : integral (1 : C) = 1)
    (F : V →ₗ[ℂ] W) (hF : (F.rTensor C).comp c.coact = d.coact.comp F) :
    ∃ s : W →ₗ[ℂ] V, (s.rTensor C).comp d.coact = c.coact.comp s ∧
      ∀ v, F (s (F v)) = F v := by
  have hsurj : Function.Surjective F.rangeRestrict := by
    intro v
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp v.property
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨t, ht⟩ := F.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨r, hr⟩ := (LinearMap.range F).subtype.exists_leftInverse_of_injective
    (LinearMap.range F).ker_subtype
  let s := t.comp r
  have hs (v : V) : F (s (F v)) = F v := by
    have hrv : r (F v) = F.rangeRestrict v := LinearMap.congr_fun hr (F.rangeRestrict v)
    change F (t (r (F v))) = F v
    rw [hrv]
    exact congrArg Subtype.val (LinearMap.congr_fun ht (F.rangeRestrict v))
  refine ⟨averageLinearMap d c integral s, averageLinearMap_colinear d c hC integral hIntegral s, ?_⟩
  intro v
  have h : TensorProduct.map F LinearMap.id (conjugationOrbit d c s (F v)) =
      F v ⊗ₜ[ℂ] (1 : C) := by
    apply tensor_eq_of_algebraicPoints hC
    intro p
    let q : Points := toConv p
    change LinearMap.tensorComponent q.ofConv.toLinearMap _ = LinearMap.tensorComponent q.ofConv.toLinearMap _
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id, conjugationOrbit_atPoint,
      ← atPoint_natural q.ofConv F hF, atPoint_natural q⁻¹.ofConv F hF, hs,
      ← atPoint_natural q⁻¹.ofConv F hF, ← pointAction_mul d, mul_inv_cancel, pointAction_one,
      LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  have e := congrArg (LinearMap.tensorComponent integral.ofConv) h
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.tensorComponent_tmul] at e
  change F (averageLinearMap d c integral s (F v)) = integral (1 : C) • F v at e
  rw [h₁, one_smul] at e
  exact e

/-- Averaging an extension over a compact group preserves the original
morphism on an equivariantly embedded submodule. -/
theorem averageLinearMap_extend {U : Type*} [AddCommGroup U] [Module ℂ U]
    (b : TauCeti.Comodule ℂ C U) (hC : AlgebraicPointsSeparate C)
    (integral : C⋆) (h₁ : integral (1 : C) = 1)
    (i : U →ₗ[ℂ] V) (q : U →ₗ[ℂ] W)
    (hi : (i.rTensor C).comp b.coact = c.coact.comp i)
    (hq : (q.rTensor C).comp b.coact = d.coact.comp q)
    (F : V →ₗ[ℂ] W) (hF : F.comp i = q) :
    (averageLinearMap c d integral F).comp i = q := by
  apply LinearMap.ext
  intro v
  have h : conjugationOrbit c d F (i v) = q v ⊗ₜ[ℂ] (1 : C) := by
    apply tensor_eq_of_algebraicPoints hC
    intro a
    let p : Points := toConv a
    change LinearMap.tensorComponent p.ofConv.toLinearMap _ =
      LinearMap.tensorComponent p.ofConv.toLinearMap _
    rw [conjugationOrbit_atPoint]
    have hi' : pointAction p⁻¹ c (i v) = i (pointAction p⁻¹ b v) :=
      atPoint_natural p⁻¹.ofConv i hi v
    have hq' (w : U) : pointAction p d (q w) = q (pointAction p b w) :=
      atPoint_natural p.ofConv q hq w
    rw [hi', show ∀ w, F (i w) = q w from LinearMap.congr_fun hF,
      hq', ← pointAction_mul b, mul_inv_cancel, pointAction_one,
      LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  change LinearMap.tensorComponent integral.ofConv (conjugationOrbit c d F (i v)) = q v
  rw [h, LinearMap.tensorComponent_tmul, h₁, one_smul]

universe u

/-- Every invariant vector in the image of a colinear linear map has an invariant preimage. -/
theorem exists_invariant_preimage_of_mem_range (hC : AlgebraicPointsSeparate C)
    (integral : C⋆) (hIntegral : IsLeftIntegral integral) (h₁ : integral (1 : C) = 1)
    (F : V →ₗ[ℂ] W) (hF : (F.rTensor C).comp c.coact = d.coact.comp F)
    (w : W) (hw : d.coact w = w ⊗ₜ[ℂ] (1 : C)) (hr : w ∈ LinearMap.range F) :
    ∃ v : V, c.coact v = v ⊗ₜ[ℂ] (1 : C) ∧ F v = w := by
  obtain ⟨s, hs, hFs⟩ := exists_colinear_generalized_inverse c d hC integral hIntegral h₁ F hF
  refine ⟨s w, ?_, ?_⟩
  · have h := LinearMap.congr_fun hs w
    change s.rTensor C (d.coact w) = c.coact (s w) at h
    rw [hw, LinearMap.rTensor_tmul] at h
    exact h.symm
  · obtain ⟨v, rfl⟩ := hr
    exact hFs v

/-- A separated affine group with a normalized integral is linearly reductive. -/
theorem isLinearlyReductive_of_normalizedIntegral (hC : AlgebraicPointsSeparate C)
    (integral : C⋆) (hIntegral : IsLeftIntegral integral) (h₁ : integral (1 : C) = 1) :
    RationalComodule.IsLinearlyReductive.{u} C := by
  intro V W _ _ _ _ c d _ p hp
  obtain ⟨s, hs, he⟩ := exists_colinear_section c d hC integral hIntegral h₁ p.toLinearMap p.map_coact hp
  exact ⟨⟨s, hs⟩, LinearMap.congr_fun he⟩

/-- The normalized integral on the trivial coalgebra summand gives linear reductivity. -/
theorem isLinearlyReductive_of_coalgebra_decomposition {ι : Type*} [DecidableEq ι]
    (D : ι → TauCeti.Subcoalgebra ℂ C) (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C)) (hC : AlgebraicPointsSeparate C) :
    RationalComodule.IsLinearlyReductive.{u} C :=
  isLinearlyReductive_of_normalizedIntegral hC (localUnit D hD {i₀})
    (integralAtTrivial_left D hD i₀ h₀) (integralAtTrivial_one D hD i₀ h₀)

end ClassicalFPP.CompactHecke
