import ClassicalFPP.CompactRegularDensity
import ClassicalFPP.CompactRegularHom
import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.ConjugateComodule
import ClassicalFPP.RationalTwist

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

universe u

variable {C ι : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {V : Type u} [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ C V) (hC : AlgebraicPointsSeparate C)

local notation "ℛ" => (algebra D : Type _)
local notation "action" => compactComoduleAction D c

include hD hfin hC in
set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite rational multiplicity spaces imply finite rank for each compact Hecke operator. -/
theorem finite_range_compactHecke_of_finiteMultiplicity
    (h : ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (d : TauCeti.Comodule ℂ C T), letI := d; letI := c; Module.Finite ℂ (Hom ℂ C T V))
    (r : ℛ) :
    FiniteDimensional ℂ (LinearMap.range ((action) r)) := by
  let _ : AddCommGroup ℛ := inferInstanceAs (AddCommGroup (algebra D).toSubmodule)
  let _ := c
  let _ := compactRegularCoaction D hD hfin
  obtain ⟨S, hS, hr⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := C) r
  let _ : FiniteDimensional ℂ ↥S := hS
  let _ : Module.Finite ℂ (Hom ℂ C S V) := h S inferInstance
  let t : S := ⟨r, hr⟩
  let ev : Hom ℂ C S V →ₗ[ℂ] V :=
    { toFun := fun f ↦ f t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let E := compactRegularHomEquiv D hD hfin c hC
  have hle : LinearMap.range ((action) r) ≤ ev.range := by
    rintro _ ⟨v, rfl⟩
    let f : BalancedTensor.intertwiners (X := ℛ)
        (NonUnitalAlgHom.lmul ℂ ℛ) (action) :=
      ⟨{ toFun := fun a ↦ (action) a v
         map_add' := fun a b ↦ LinearMap.congr_fun (map_add (action) a b) v
         map_smul' := fun z a ↦ LinearMap.congr_fun (map_smul (action) z a) v },
        fun a b ↦ LinearMap.congr_fun ((action).map_mul a b) v⟩
    exact ⟨(E f).comp S.subtype, rfl⟩
  let _ : FiniteDimensional ℂ ev.range := Module.Finite.range ev
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

include hfin hC in
/-- In particular, inversion of the local identities has finite rank on a
rational module with finite multiplicities. -/
theorem finite_range_inverseCut_of_finiteMultiplicity
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
    (h : ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (d : TauCeti.Comodule ℂ C T), letI := d; letI := c; Module.Finite ℂ (Hom ℂ C T V))
    (s : Finset ι) : FiniteDimensional ℂ (LinearMap.range (inverseCut D hD c s)) := by
  let r := localUnit D hD s
  let r' : ℛ := ⟨convolutionAntipode (r : WithConv (C →ₗ[ℂ] ℂ)),
    convolutionAntipode_mem_compactHecke D hD hfin i₀ h₀ r⟩
  exact finite_range_compactHecke_of_finiteMultiplicity D hD hfin c hC h r'

end ClassicalFPP.CompactHecke

namespace ClassicalFPP.RationalComodule

universe u w

variable {C V T : Type u} {W : Type w} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup T] [Module ℂ T]

/-- A finite complex vector space of comodule homomorphisms is Noetherian. -/
theorem comoduleHom_isNoetherian_of_finite {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [TauCeti.Comodule ℂ C M] [TauCeti.Comodule ℂ C N]
    [Module.Finite ℂ (Hom ℂ C M N)] : IsNoetherian ℂ (Hom ℂ C M N) := by
  let F : Hom ℂ C M N →ₗ[ℂ] (M →ₗ[ℂ] N) :=
    { toFun := Hom.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let _ : FiniteDimensional ℂ F.range := Module.Finite.range F
  apply isNoetherian_of_injective F.rangeRestrict
  intro f g h
  apply Hom.ext
  exact LinearMap.congr_fun (congrArg Subtype.val h)

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite multiplicities are preserved upon tensoring with a finite-dimensional
rational module. -/
theorem finite_hom_tensor_of_finiteMultiplicity
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ C V) (d : TauCeti.Comodule ℂ C W)
    (e : TauCeti.Comodule ℂ C T) (hC : AlgebraicPointsSeparate C)
    (h : ∀ (S : Type (max u w)) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
      (a : TauCeti.Comodule ℂ C S), letI := a; letI := c; Module.Finite ℂ (Hom ℂ C S V)) :
    letI := c; letI := d; letI := e; letI := tensor ℂ C W V
    Module.Finite ℂ (Hom ℂ C T (W ⊗[ℂ] V)) := by
  let _ := c
  let _ := d
  let _ := e
  let Wv := Module.Dual ℂ W
  let dv := finiteDual d hC
  let _ := dv
  let WV := tensor ℂ C W V
  let TW := tensor ℂ C T Wv
  let _ := WV
  let _ := TW
  let L : (W ⊗[ℂ] V) ≃ₗ[ℂ] (Wv →ₗ[ℂ] V) :=
    (TensorProduct.congr (Module.evalEquiv ℂ W) (LinearEquiv.refl ℂ V)).trans
      (dualTensorHomEquiv ℂ Wv V)
  have hL (w : W) (v : V) (φ : Wv) : L (w ⊗ₜ[ℂ] v) φ = φ w • v := by
    change dualTensorHom ℂ Wv V
      ((Module.evalEquiv ℂ W) w ⊗ₜ[ℂ] v) φ = _
    rfl
  have hpoint (p : WithConv (C →ₐ[ℂ] ℂ)) (z : W ⊗[ℂ] V) (φ : Wv) :
      L (atPoint p.ofConv WV z) (atPoint p.ofConv dv φ) = atPoint p.ofConv c (L z φ) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul w v =>
      rw [atPoint_tensor p.ofConv d c, hL, hL, finiteDual_atPoint,
        ← atPoint_convMul, inv_mul_cancel, atPoint_convOne, map_smul]
  let G (f : Hom ℂ C T (W ⊗[ℂ] V)) : Hom ℂ C (T ⊗[ℂ] Wv) V := by
    let g := TensorProduct.lift (L.toLinearMap.comp f.toLinearMap)
    refine ⟨g, colinear_of_algebraicPoints hC (c := TW) (d := c) g ?_⟩
    intro p
    have hp : g.comp (atPoint p TW) = (atPoint p c).comp g := by
      apply TensorProduct.ext'
      intro t φ
      change g (atPoint p TW (t ⊗ₜ[ℂ] φ)) = atPoint p c (g (t ⊗ₜ[ℂ] φ))
      rw [atPoint_tensor p e dv]
      change L (f (atPoint p e t)) (atPoint p dv φ) = atPoint p c (L (f t) φ)
      have hn : f (atPoint p e t) = atPoint p WV (f t) :=
        (atPoint_natural p f.toLinearMap f.map_coact t).symm
      rw [hn]
      exact hpoint (toConv p) (f t) φ
    exact LinearMap.congr_fun hp
  let M : Hom ℂ C T (W ⊗[ℂ] V) →ₗ[ℂ] Hom ℂ C (T ⊗[ℂ] Wv) V :=
    { toFun := G
      map_add' := fun f g ↦ Hom.ext (fun z ↦
        LinearMap.congr_fun (by
          apply TensorProduct.ext'
          intro t φ
          change L (f t + g t) φ = L (f t) φ + L (g t) φ
          rw [map_add, LinearMap.add_apply]) z)
      map_smul' := fun r f ↦ Hom.ext (fun z ↦
        LinearMap.congr_fun (by
          apply TensorProduct.ext'
          intro t φ
          change L (r • f t) φ = r • L (f t) φ
          rw [map_smul, LinearMap.smul_apply]) z) }
  let _ : Module.Finite ℂ (Hom ℂ C (T ⊗[ℂ] Wv) V) := h _ TW
  let _ : IsNoetherian ℂ (Hom ℂ C (T ⊗[ℂ] Wv) V) := comoduleHom_isNoetherian_of_finite
  apply Module.Finite.of_injective M
  intro f g hfg
  apply Hom.ext
  intro t
  apply L.injective
  apply LinearMap.ext
  intro φ
  exact congrArg (fun a : Hom ℂ C (T ⊗[ℂ] Wv) V ↦ a (t ⊗ₜ[ℂ] φ)) hfg

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- A rational map whose image contains every map from a fixed source gives
a bound on that source's multiplicity by the normalized-integral splitting. -/
theorem finite_hom_of_range_le
    (c : TauCeti.Comodule ℂ C V) (d : TauCeti.Comodule ℂ C W)
    (e : TauCeti.Comodule ℂ C T) (hC : AlgebraicPointsSeparate C)
    (integral : WithConv (C →ₗ[ℂ] ℂ)) (hi : CompactHecke.IsLeftIntegral integral)
    (h1 : integral (1 : C) = 1)
    (F : W →ₗ[ℂ] V) (hF : (F.rTensor C).comp d.coact = c.coact.comp F)
    (h : letI := d; letI := e; Module.Finite ℂ (Hom ℂ C T W))
    (hr : letI := c; letI := e; ∀ f : Hom ℂ C T V, f.toLinearMap.range ≤ F.range) :
    letI := c; letI := e; Module.Finite ℂ (Hom ℂ C T V) := by
  let _ := c
  let _ := d
  let _ := e
  let _ : Module.Finite ℂ (Hom ℂ C T W) := h
  let _ : IsNoetherian ℂ (Hom ℂ C T W) := comoduleHom_isNoetherian_of_finite
  obtain ⟨s, hs, he⟩ := CompactHecke.exists_colinear_generalized_inverse d c hC integral hi h1 F hF
  let g : Hom ℂ C V W := ⟨s, hs⟩
  let L : Hom ℂ C T V →ₗ[ℂ] Hom ℂ C T W :=
    { toFun := fun f ↦ g.comp f
      map_add' := fun f g ↦ Hom.ext (fun t ↦ s.map_add (f t) (g t))
      map_smul' := fun r f ↦ Hom.ext (fun t ↦ s.map_smul r (f t)) }
  apply Module.Finite.of_injective L
  intro f f' hff'
  apply Hom.ext
  intro t
  have hsplit (k : Hom ℂ C T V) : F (s (k t)) = k t := by
    obtain ⟨w, hw⟩ := hr k (LinearMap.mem_range_self k.toLinearMap t)
    change F w = k t at hw
    rw [← hw, he]
  exact (hsplit f).symm.trans ((congrArg (fun k : Hom ℂ C T W ↦ F (k t)) hff').trans (hsplit f'))

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Conjugating the coordinate and vector spaces preserves finite multiplicities. -/
theorem finite_hom_conjugate_of_finiteMultiplicity
    [FiniteDimensional ℂ T] (γ : CoordinateConjugation C) (hC : AlgebraicPointsSeparate C)
    (c : TauCeti.Comodule ℂ C V) (e : TauCeti.Comodule ℂ C T)
    (h : ∀ (S : Type u) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
      (a : TauCeti.Comodule ℂ C S), letI := a; letI := c; Module.Finite ℂ (Hom ℂ C S V)) :
    letI := e; letI := conjugateCoaction γ c hC
    Module.Finite ℂ (Hom ℂ C T (ConjugateSpace V)) := by
  let cv := conjugateCoaction γ c hC
  let ct := conjugateCoaction γ e hC
  let _ := c
  let _ := e
  let _ := cv
  let _ := ct
  let ev := ConjugateSpace.of V
  let et := ConjugateSpace.of T
  let G (f : Hom ℂ C T (ConjugateSpace V)) : Hom ℂ C (ConjugateSpace T) V := by
    let g : ConjugateSpace T →ₗ[ℂ] V :=
      ev.symm.toLinearMap.comp (f.toLinearMap.comp et.symm.toLinearMap)
    have he (t : T) : g (et t) = ev.symm (f t) := by
      change ev.symm (f (et.symm (et t))) = _
      rw [et.symm_apply_apply]
    refine ⟨g, colinear_of_algebraicPoints hC (c := ct) (d := c) g ?_⟩
    intro p z
    obtain ⟨t, rfl⟩ := et.surjective z
    obtain ⟨v, hv⟩ := ev.surjective (f t)
    let q : WithConv (C →ₐ[ℂ] ℂ) := toConv p
    have hq : f (atPoint (γ.point q).ofConv e t) = atPoint (γ.point q).ofConv cv (f t) :=
      (atPoint_natural (γ.point q).ofConv f.toLinearMap f.map_coact t).symm
    change g (atPoint q.ofConv ct (et t)) = atPoint q.ofConv c (g (et t))
    rw [conjugateCoaction_atPoint, he, hq, ← hv, conjugateCoaction_atPoint,
      γ.point_involutive, he, ← hv, ev.symm_apply_apply, ev.symm_apply_apply]
  let M : Hom ℂ C T (ConjugateSpace V) →ₗ⋆[ℂ] Hom ℂ C (ConjugateSpace T) V :=
    { toFun := G
      map_add' := fun f g ↦ Hom.ext (fun t ↦ ev.symm.map_add (f (et.symm t)) (g (et.symm t)))
      map_smul' := fun r f ↦ Hom.ext (fun t ↦ ev.symm.map_smulₛₗ r (f (et.symm t))) }
  let _ : FiniteDimensional ℂ (ConjugateSpace T) :=
    Module.Finite.of_surjective et.toLinearMap et.surjective
  let _ : Module.Finite ℂ (Hom ℂ C (ConjugateSpace T) V) := h _ ct
  let _ : IsNoetherian ℂ (Hom ℂ C (ConjugateSpace T) V) := comoduleHom_isNoetherian_of_finite
  apply Module.Finite.of_injective M
  intro f g hfg
  apply Hom.ext
  intro t
  apply ev.symm.injective
  have hp := congrArg (fun k : Hom ℂ C (ConjugateSpace T) V ↦ k (et t)) hfg
  change ev.symm (f (et.symm (et t))) = ev.symm (g (et.symm (et t))) at hp
  rwa [et.symm_apply_apply] at hp

set_option maxHeartbeats 780000 in
set_option backward.isDefEq.respectTransparency false in
/-- A group-like character twist preserves finite rational multiplicities. -/
theorem finite_hom_twist_of_finiteMultiplicity [FiniteDimensional ℂ T]
    (hC : AlgebraicPointsSeparate C) (χ : GroupLike ℂ C)
    (c : TauCeti.Comodule ℂ C V) (e : TauCeti.Comodule ℂ C T)
    (h : ∀ (S : Type u) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
      (a : TauCeti.Comodule ℂ C S), letI := a; letI := c; Module.Finite ℂ (Hom ℂ C S V)) :
    letI := e; letI := c; letI := twist (V := V) χ; Module.Finite ℂ (Hom ℂ C T V) := by
  let c' := @twist C V _ _ _ _ c χ
  let τ : TauCeti.Comodule ℂ C ℂ := TauCeti.Comodule.trivial
  let d := @twist C ℂ _ _ _ _ τ χ
  let _ := d
  let _ := c
  let _ := e
  let D := tensor ℂ C ℂ V
  let _ := D
  let _ := c'
  let L := TensorProduct.mk ℂ ℂ V (1 : ℂ)
  have hL : Function.Injective L := by
    intro v w hvw
    simpa only [L, TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul] using
      congrArg (TensorProduct.lid ℂ V) hvw
  have hshift {Y : Type u} [AddCommGroup Y] [Module ℂ Y] (p : C →ₐ[ℂ] ℂ) (z : Y ⊗[ℂ] C) :
      LinearMap.tensorComponent p.toLinearMap (shift Y (χ : C) z) =
        p (χ : C) • LinearMap.tensorComponent p.toLinearMap z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
    | tmul y a =>
      simp [shift, LinearMap.lTensor_tmul, LinearMap.tensorComponent_tmul, smul_smul, mul_comm]
  let j : Hom ℂ C V (ℂ ⊗[ℂ] V) := by
    refine ⟨L, colinear_of_algebraicPoints hC (c := c') (d := D) L ?_⟩
    intro p v
    change L (LinearMap.tensorComponent p.toLinearMap (shift V (χ : C) (c.coact v))) =
      atPoint p D ((1 : ℂ) ⊗ₜ[ℂ] v)
    rw [hshift p, atPoint_tensor p d c, map_smul]
    have hd : atPoint p d (1 : ℂ) = p (χ : C) • (1 : ℂ) := by
      change LinearMap.tensorComponent p.toLinearMap (shift ℂ (χ : C) ((1 : ℂ) ⊗ₜ[ℂ] (1 : C))) = _
      simp [shift, LinearMap.lTensor_tmul, LinearMap.tensorComponent_tmul]
    rw [hd]
    exact TensorProduct.smul_tmul' (p (χ : C)) (1 : ℂ) (atPoint p c v)
  let J : Hom ℂ C T V →ₗ[ℂ] Hom ℂ C T (ℂ ⊗[ℂ] V) :=
    { toFun := fun f ↦ j.comp f
      map_add' := fun f g ↦ Hom.ext (fun t ↦ L.map_add (f t) (g t))
      map_smul' := fun r f ↦ Hom.ext (fun t ↦ L.map_smul r (f t)) }
  let _ : Module.Finite ℂ (Hom ℂ C T (ℂ ⊗[ℂ] V)) :=
    finite_hom_tensor_of_finiteMultiplicity c d e hC h
  let _ : IsNoetherian ℂ (Hom ℂ C T (ℂ ⊗[ℂ] V)) := comoduleHom_isNoetherian_of_finite
  apply Module.Finite.of_injective J
  intro f g hfg
  apply Hom.ext
  intro t
  exact hL (congrArg (fun k : Hom ℂ C T (ℂ ⊗[ℂ] V) ↦ k t) hfg)

end ClassicalFPP.RationalComodule
