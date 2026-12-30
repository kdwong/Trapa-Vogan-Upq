import ClassicalFPP.CompactDualRegular

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

variable {C ι V : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (c : TauCeti.Comodule ℂ C V) (hC : AlgebraicPointsSeparate C)

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "R" => (algebra D : Type _)
local notation "reg" => NonUnitalAlgHom.lmul ℂ R
local notation "e" => localUnit D hD
local notation "Rdual" => RestrictedDual c hC
local notation "ev" => restrictedDualEvaluation c hC
local notation "a" => compactComoduleAction (W := Rdual) D (restrictedDualCoaction c hC)
local notation "RHom" => BalancedTensor.intertwiners (X := R) (Y := Rdual) reg a

/-- Inversion transfers a compact local identity to a projection on the argument of a dual. -/
def inverseCut (s : Finset ι) : Module.End ℂ V :=
  (LinearMap.tensorComponent (convolutionAntipode (e s : C⋆)).ofConv).comp c.coact

theorem inverseCut_eventually_id (v : V) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → inverseCut D hD c t v = v := by
  let E : C →ₗ[ℂ] ℂ := Coalgebra.counit
  have h (z : V ⊗[ℂ] C) : ∃ s : Finset ι, ∀ t, s ⊆ t →
      LinearMap.tensorComponent (convolutionAntipode (e t : C⋆)).ofConv z =
        LinearMap.tensorComponent E z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun _ _ ↦ by simp⟩
    | tmul v x =>
      obtain ⟨s, hs⟩ := localUnit_eventually_counit D hD (HopfAlgebra.antipode ℂ x)
      refine ⟨s, fun t ht ↦ ?_⟩
      rw [LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul]
      change ((e t : C⋆) (HopfAlgebra.antipode ℂ x)) • v = E x • v
      rw [hs t ht, HopfAlgebra.counit_antipode]
    | add z z' hz hz' =>
      obtain ⟨s, hs⟩ := hz
      obtain ⟨t, ht⟩ := hz'
      exact ⟨s ∪ t, fun u hu ↦ by simp only
        [map_add, hs u (Finset.subset_union_left.trans hu), ht u (Finset.subset_union_right.trans hu)]⟩
  obtain ⟨s, hs⟩ := h (c.coact v)
  let := c
  exact ⟨s, fun t ht ↦ (hs t ht).trans (counit_component v)⟩

private theorem orbit_compatible (F : RHom) (s t : Finset ι) (hst : s ⊆ t) (v : V) :
    ev (F.val (e s)) v = ev (F.val (e t)) (inverseCut D hD c s v) := by
  have h : F.val (e s) = a (e s) (F.val (e t)) :=
    (congrArg F.val (localUnit_mul_of_subset D hD s t hst)).symm.trans (F.property (e s) (e t))
  calc
    _ = ev (a (e s) (F.val (e t))) v := congrArg (fun z ↦ ev z v) h
    _ = _ := LinearMap.congr_fun (restrictedDual_fullDualAction c hC (e s : C⋆) (F.val (e t))) v

private def gluedValue (F : RHom) (v : V) : ℂ :=
  ev (F.val (e (inverseCut_eventually_id D hD c v).choose)) v

private theorem gluedValue_eq (F : RHom) (v : V) (s : Finset ι)
    (hs : inverseCut D hD c s v = v) :
    gluedValue D hD c hC F v = ev (F.val (e s)) v := by
  let t := (inverseCut_eventually_id D hD c v).choose
  let u := t ∪ s
  have ht : inverseCut D hD c t v = v :=
    (inverseCut_eventually_id D hD c v).choose_spec t (Finset.Subset.refl t)
  change ev (F.val (e t)) v = ev (F.val (e s)) v
  rw [orbit_compatible D hD c hC F t u Finset.subset_union_left v,
    orbit_compatible D hD c hC F s u Finset.subset_union_right v, ht, hs]

private def gluedFunctional (F : RHom) : Module.Dual ℂ V where
  toFun := gluedValue D hD c hC F
  map_add' v w := by
    let s := (inverseCut_eventually_id D hD c v).choose ∪ (inverseCut_eventually_id D hD c w).choose
    have hv := (inverseCut_eventually_id D hD c v).choose_spec s Finset.subset_union_left
    have hw := (inverseCut_eventually_id D hD c w).choose_spec s Finset.subset_union_right
    have h : inverseCut D hD c s (v + w) = v + w := by rw [map_add, hv, hw]
    rw [gluedValue_eq D hD c hC F _ s h, gluedValue_eq D hD c hC F v s hv,
      gluedValue_eq D hD c hC F w s hw, map_add]
  map_smul' z v := by
    let s := (inverseCut_eventually_id D hD c v).choose
    have hv := (inverseCut_eventually_id D hD c v).choose_spec s (Finset.Subset.refl s)
    have h : inverseCut D hD c s (z • v) = z • v := by rw [map_smul, hv]
    rw [gluedValue_eq D hD c hC F _ s h, gluedValue_eq D hD c hC F v s hv, map_smul]
    rfl

private def orbitLinear : Module.Dual ℂ V →ₗ[ℂ] RHom where
  toFun := compactDualOrbit D hD hfin c hC
  map_add' φ ψ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply restrictedDualEvaluation_injective c hC
    change ev ((compactDualOrbit D hD hfin c hC (φ + ψ)).val f) =
      ev ((compactDualOrbit D hD hfin c hC φ).val f + (compactDualOrbit D hD hfin c hC ψ).val f)
    rw [map_add, compactDualOrbit_evaluation, compactDualOrbit_evaluation, compactDualOrbit_evaluation, map_add]
  map_smul' z φ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply restrictedDualEvaluation_injective c hC
    change ev ((compactDualOrbit D hD hfin c hC (z • φ)).val f) =
      ev (z • (compactDualOrbit D hD hfin c hC φ).val f)
    rw [map_smul, compactDualOrbit_evaluation, compactDualOrbit_evaluation, map_smul]

/-- The full linear dual is the regular-module completion of the rational contragredient. -/
def compactDualCompletionEquiv : Module.Dual ℂ V ≃ₗ[ℂ] RHom where
  __ := orbitLinear D hD hfin c hC
  invFun := gluedFunctional D hD c hC
  left_inv φ := by
    apply LinearMap.ext
    intro v
    obtain ⟨s, h⟩ := inverseCut_eventually_id D hD c v
    have hs := h s (Finset.Subset.refl s)
    change gluedValue D hD c hC (compactDualOrbit D hD hfin c hC φ) v = φ v
    rw [gluedValue_eq D hD c hC _ _ s hs, compactDualOrbit_evaluation]
    exact congrArg φ hs
  right_inv F := by
    let F' := compactDualOrbit D hD hfin c hC (gluedFunctional D hD c hC F)
    have h (s : Finset ι) : F'.val (e s) = F.val (e s) := by
      apply restrictedDualEvaluation_injective c hC
      apply LinearMap.ext
      intro v
      let w := inverseCut D hD c s v
      obtain ⟨t, ht⟩ := inverseCut_eventually_id D hD c w
      let u := t ∪ s
      have hu := ht u Finset.subset_union_left
      change ev ((compactDualOrbit D hD hfin c hC (gluedFunctional D hD c hC F)).val (e s)) v =
        ev (F.val (e s)) v
      rw [compactDualOrbit_evaluation]
      change gluedValue D hD c hC F w = _
      rw [gluedValue_eq D hD c hC F w u hu]
      exact (orbit_compatible D hD c hC F s u Finset.subset_union_right v).symm
    change F' = F
    apply Subtype.ext
    apply LinearMap.ext
    intro k
    obtain ⟨s, hs⟩ := compactRegular_rightUnit D hD k
    have hk := hs s (Finset.Subset.refl s)
    calc
      F'.val k = a k (F'.val (e s)) := (congrArg F'.val hk).symm.trans (F'.property k (e s))
      _ = a k (F.val (e s)) := congrArg (a k) (h s)
      _ = F.val k := (F.property k (e s)).symm.trans (congrArg F.val hk)

@[simp] theorem compactDualCompletionEquiv_evaluation (φ : Module.Dual ℂ V) (f : R) :
    ev ((compactDualCompletionEquiv D hD hfin c hC φ).val f) = fullDualAction c (f : C⋆) φ :=
  compactDualOrbit_evaluation D hD hfin c hC φ f

end ClassicalFPP.CompactHecke

