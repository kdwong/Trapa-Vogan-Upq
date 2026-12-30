import ClassicalFPP.CompactHecke

noncomputable section

open WithConv TauCeti.Comodule
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

variable {C : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)

/-- A right comodule carries the left convolution action by contraction with its coaction. -/
def comoduleAction (V : Type*) [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ C V] :
    C⋆ →ₐ[ℂ] Module.End ℂ V := by
  let action : C⋆ →ₗ[ℂ] Module.End ℂ V :=
    { toFun := fun f ↦ coactComponent f.ofConv
      map_add' := fun f g ↦ by simp [coactComponent, LinearMap.add_comp]
      map_smul' := fun c f ↦ by simp [coactComponent, LinearMap.smul_comp] }
  refine AlgHom.ofLinearMap action ?_ ?_
  · apply LinearMap.ext
    intro v
    change LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (coact (C := C) v) = v
    rw [LinearMap.tensorComponent_def, LinearMap.comp_apply, lTensor_counit_coact]
    exact one_smul ℂ v
  · intro f g
    have h :
        f.ofConv.comp (LinearMap.tensorComponent g.ofConv) =
          (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map f.ofConv g.ofConv) := by
      apply TensorProduct.ext'
      intro x y
      simp [smul_eq_mul, mul_comm]
    apply LinearMap.ext
    intro v
    change coactComponent (f * g).ofConv v = coactComponent f.ofConv (coactComponent g.ofConv v)
    rw [coactComponent_coactComponent, LinearMap.convMul_def, ofConv_toConv,
      ← LinearMap.comp_assoc (Coalgebra.comul : C →ₗ[ℂ] C ⊗[ℂ] C)
        (LinearMap.tensorComponent g.ofConv) f.ofConv, h, LinearMap.comp_assoc]

@[simp] theorem comoduleAction_apply (V : Type*) [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ C V] (f : C⋆) (v : V) :
    comoduleAction V f v = coactComponent f.ofConv v := rfl

section LocalAction

variable {ι : Type*} [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))

private theorem exists_localUnit_eq_counit (x : C) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → (localUnit D hD t : C⋆) x = Coalgebra.counit (R := ℂ) x := by
  let A := fun i ↦ (D i).toSubmodule
  obtain ⟨x, rfl⟩ := hD.surjective x
  change ∃ s : Finset ι, ∀ t, s ⊆ t →
    (localUnit D hD t : C⋆) (DirectSum.coeLinearMap A x) =
      Coalgebra.counit (R := ℂ) (DirectSum.coeLinearMap A x)
  induction x using DirectSum.induction_on with
  | zero =>
    exact ⟨∅, fun t _ ↦ by
      change (localUnit D hD t : C⋆).ofConv (DirectSum.coeLinearMap A 0) = _
      simp only [map_zero]⟩
  | of i x =>
    refine ⟨{i}, fun t ht ↦ ?_⟩
    rw [DirectSum.coeLinearMap_of, localUnit_apply D hD t i x x.property, if_pos (ht (by simp))]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun u h ↦ ?_⟩
    change (localUnit D hD u : C⋆).ofConv (DirectSum.coeLinearMap A (x + y)) = _
    simp only [map_add]
    exact congrArg₂ (· + ·) (hs u (Finset.subset_union_left.trans h))
      (ht u (Finset.subset_union_right.trans h))

/-- On any fixed coordinate, the local identities eventually agree with the counit. -/
theorem localUnit_eventually_counit (x : C) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → (localUnit D hD t : C⋆) x = Coalgebra.counit (R := ℂ) x :=
  exists_localUnit_eq_counit D hD x

/-- Each vector in a rational comodule is fixed by the counit on some finite set of summands. -/
theorem exists_localUnit_action {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ C V] (v : V) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → comoduleAction V (localUnit D hD t : C⋆) v = v := by
  have hv : LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (coact (C := C) v) = v := by
    rw [LinearMap.tensorComponent_def, LinearMap.comp_apply, lTensor_counit_coact]
    exact one_smul ℂ v
  have h (z : V ⊗[ℂ] C) :
      ∃ s : Finset ι, ∀ t, s ⊆ t →
        LinearMap.tensorComponent (localUnit D hD t : C⋆).ofConv z =
          LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun _ _ ↦ by simp only [map_zero]⟩
    | tmul v x =>
      obtain ⟨s, hs⟩ := exists_localUnit_eq_counit D hD x
      exact ⟨s, fun t ht ↦ by simp only [LinearMap.tensorComponent_tmul, hs t ht]⟩
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      refine ⟨s ∪ t, fun u h ↦ ?_⟩
      simp only [map_add]
      exact congrArg₂ (· + ·) (hs u (Finset.subset_union_left.trans h))
        (ht u (Finset.subset_union_right.trans h))
  obtain ⟨s, hs⟩ := h (coact (C := C) v)
  exact ⟨s, fun t ht ↦ (hs t ht).trans hv⟩

end LocalAction

/-- Precomposition along a coalgebra homomorphism is a map of convolution algebras. -/
def pullback {A : Type*} [AddCommGroup A] [Module ℂ A] [Coalgebra ℂ A] (r : A →ₗc[ℂ] C) :
    C⋆ →ₐ[ℂ] WithConv (A →ₗ[ℂ] ℂ) := by
  let f : C⋆ →ₗ[ℂ] WithConv (A →ₗ[ℂ] ℂ) :=
    { toFun := fun g ↦ WithConv.toConv (g.ofConv.comp r.toLinearMap)
      map_add' := fun g h ↦ by simp only [ofConv_add, LinearMap.add_comp, toConv_add]
      map_smul' := fun a g ↦ by simp only [ofConv_smul, LinearMap.smul_comp, toConv_smul, RingHom.id_apply] }
  refine AlgHom.ofLinearMap f ?_ ?_
  · apply WithConv.ext
    change ((Algebra.linearMap ℂ ℂ).comp Coalgebra.counit).comp r.toLinearMap = _
    rw [LinearMap.comp_assoc, r.counit_comp]
    rfl
  · intro g h
    apply WithConv.ext
    exact LinearMap.convMul_comp_coalgHom_distrib g h r

/-- An arbitrary convolution functional acts on the compact Hecke algebra by right multiplication. -/
def rightMul {ι : Type*} (D : ι → TauCeti.Subcoalgebra ℂ C) (f : C⋆) :
    algebra D →ₗ[ℂ] algebra D where
  toFun g := ⟨(g : C⋆) * f, by
    obtain ⟨s, hs⟩ := g.property
    exact ⟨s, SupportedOn.mul_right D hs f⟩⟩
  map_add' g h := Subtype.ext (add_mul (g : C⋆) h f)
  map_smul' c g := Subtype.ext (smul_mul_assoc c (g : C⋆) f)

/-- The right action along a coalgebra homomorphism uses convolution multipliers. -/
theorem rightMul_pullback_comp {A ι : Type*} [AddCommGroup A] [Module ℂ A] [Coalgebra ℂ A]
    (D : ι → TauCeti.Subcoalgebra ℂ A) (r : A →ₗc[ℂ] C) (f g : C⋆) :
    (rightMul D (pullback r g)).comp (rightMul D (pullback r f)) =
      rightMul D (pullback r (f * g)) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((x : WithConv (A →ₗ[ℂ] ℂ)) * pullback r f) * pullback r g =
    (x : WithConv (A →ₗ[ℂ] ℂ)) * pullback r (f * g)
  rw [mul_assoc, map_mul]

end ClassicalFPP.CompactHecke

