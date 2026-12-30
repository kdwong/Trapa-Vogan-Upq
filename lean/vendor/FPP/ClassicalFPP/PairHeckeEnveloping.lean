import SharedGK.Modules.Basic
import ClassicalFPP.PairHeckeLocalUnits
import ClassicalFPP.PairHeckeCompact

noncomputable section

open scoped DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

variable {C ι g V : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (a : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ V)
  (ha : ∀ (v : V), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
    a (tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) v = v)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "j" => tensorQuotient D hD hfin P hP
local notation "e" => CompactHecke.localUnit D hD

private theorem eventually_action (u : 𝕌) (v : V) (s : Finset ι)
    (hs : a (j (1 ⊗ₜ[ℂ] e s)) v = v) :
    ∃ p : Finset ι, ∀ t, p ⊆ t → a (j (u ⊗ₜ[ℂ] e t)) v = a (j (u ⊗ₜ[ℂ] e s)) v := by
  obtain ⟨p, hp⟩ := exists_mul_tmul_left D hD hfin P hP u 1 (e s)
  refine ⟨p, fun t ht ↦ ?_⟩
  have h : j (u ⊗ₜ[ℂ] e t) * j (1 ⊗ₜ[ℂ] e s) = j (u ⊗ₜ[ℂ] e s) := by
    simpa only [tensorQuotient, LinearMap.coe_mk, AddHom.coe_mk, mul_one] using hp t ht
  calc
    _ = a (j (u ⊗ₜ[ℂ] e t)) (a (j (1 ⊗ₜ[ℂ] e s)) v) := congrArg _ hs.symm
    _ = a (j (u ⊗ₜ[ℂ] e t) * j (1 ⊗ₜ[ℂ] e s)) v := by rw [map_mul, Module.End.mul_apply]
    _ = _ := congrArg (fun k ↦ a k v) h

include ha in
private theorem exists_action (u : 𝕌) (v : V) :
    ∃ w : V, ∃ p : Finset ι, ∀ t, p ⊆ t → a (j (u ⊗ₜ[ℂ] e t)) v = w := by
  obtain ⟨s, hs⟩ := ha v
  exact ⟨a (j (u ⊗ₜ[ℂ] e s)) v, eventually_action D hD hfin P hP a u v s (hs s Finset.Subset.rfl)⟩

private def envelopingAt (u : 𝕌) (v : V) : V :=
  Classical.choose (exists_action D hD hfin P hP a ha u v)

include ha in
private theorem envelopingAt_eq (u : 𝕌) (v : V) (s : Finset ι)
    (hs : a (j (1 ⊗ₜ[ℂ] e s)) v = v) :
    envelopingAt D hD hfin P hP a ha u v = a (j (u ⊗ₜ[ℂ] e s)) v := by
  obtain ⟨p, hp⟩ := Classical.choose_spec (exists_action D hD hfin P hP a ha u v)
  obtain ⟨t, ht⟩ := eventually_action D hD hfin P hP a u v s hs
  exact (hp (p ∪ t) Finset.subset_union_left).symm.trans (ht (p ∪ t) Finset.subset_union_right)

local notation "E" => envelopingAt D hD hfin P hP a ha
local notation "Eeq" => envelopingAt_eq D hD hfin P hP a ha

section LinearAction
attribute [local irreducible] tensorQuotient quotient ofTensor envelopingAt

private def envelopingLinear (u : 𝕌) : Module.End ℂ V where
  toFun := E u
  map_add' v w := by
    obtain ⟨s, hs⟩ := ha v
    obtain ⟨t, ht⟩ := ha w
    have hv := hs (s ∪ t) Finset.subset_union_left
    have hw := ht (s ∪ t) Finset.subset_union_right
    have h : a (j (1 ⊗ₜ[ℂ] e (s ∪ t))) (v + w) = v + w := by rw [map_add, hv, hw]
    rw [Eeq u (v + w) (s ∪ t) h, Eeq u v (s ∪ t) hv, Eeq u w (s ∪ t) hw, map_add]
  map_smul' k v := by
    obtain ⟨s, hs⟩ := ha v
    have hv := hs s Finset.Subset.rfl
    have h : a (j (1 ⊗ₜ[ℂ] e s)) (k • v) = k • v := by rw [map_smul, hv]
    change E u (k • v) = k • E u v
    exact (Eeq u (k • v) s h).trans
      (((a (j (u ⊗ₜ[ℂ] e s))).map_smul k v).trans (congrArg (k • ·) (Eeq u v s hv).symm))

private def linearAction : 𝕌 →ₗ[ℂ] Module.End ℂ V where
  toFun := envelopingLinear D hD hfin P hP a ha
  map_add' u w := by
    apply LinearMap.ext
    intro v
    obtain ⟨s, hs⟩ := ha v
    have hv := hs s Finset.Subset.rfl
    change E (u + w) v = E u v + E w v
    let T : 𝕌 →ₗ[ℂ] algebra D hD hfin P hP :=
      (tensorQuotient D hD hfin P hP).comp ((TensorProduct.mk ℂ 𝕌 ℛ).flip (e s))
    let A : algebra D hD hfin P hP →ₗ[ℂ] Module.End ℂ V :=
      { toFun := a, map_add' := map_add a, map_smul' := map_smul a }
    let F := (LinearMap.applyₗ (R := ℂ) v).comp (A.comp T)
    exact (Eeq (u + w) v s hv).trans ((F.map_add u w).trans
      (congrArg₂ (· + ·) (Eeq u v s hv).symm (Eeq w v s hv).symm))
  map_smul' k u := by
    apply LinearMap.ext
    intro v
    obtain ⟨s, hs⟩ := ha v
    have hv := hs s Finset.Subset.rfl
    change E (k • u) v = k • E u v
    let T : 𝕌 →ₗ[ℂ] algebra D hD hfin P hP :=
      (tensorQuotient D hD hfin P hP).comp ((TensorProduct.mk ℂ 𝕌 ℛ).flip (e s))
    let A : algebra D hD hfin P hP →ₗ[ℂ] Module.End ℂ V :=
      { toFun := a, map_add' := map_add a, map_smul' := map_smul a }
    let F := (LinearMap.applyₗ (R := ℂ) v).comp (A.comp T)
    exact (Eeq (k • u) v s hv).trans ((F.map_smul k u).trans
      (congrArg (k • ·) (Eeq u v s hv).symm))

end LinearAction

/-- The enveloping action on a Hecke module with compact local identities. -/
def envelopingRepresentation : 𝕌 →ₐ[ℂ] Module.End ℂ V := by
  refine AlgHom.ofLinearMap (linearAction D hD hfin P hP a ha) ?_ ?_
  · apply LinearMap.ext
    intro v
    obtain ⟨s, hs⟩ := ha v
    have hv := hs s Finset.Subset.rfl
    exact (Eeq 1 v s hv).trans hv
  · intro u w
    apply LinearMap.ext
    intro v
    obtain ⟨s, hs⟩ := ha v
    have hv := hs s Finset.Subset.rfl
    obtain ⟨p, hp⟩ := exists_mul_tmul_left D hD hfin P hP u w (e s)
    obtain ⟨t, ht⟩ := ha (E w v)
    change E (u * w) v = E u (E w v)
    rw [Eeq (u * w) v s hv, Eeq u (E w v) (p ∪ t) (ht (p ∪ t) Finset.subset_union_right),
      Eeq w v s hv]
    have h : j (u ⊗ₜ[ℂ] e (p ∪ t)) * j (w ⊗ₜ[ℂ] e s) = j ((u * w) ⊗ₜ[ℂ] e s) := by
      simpa only [tensorQuotient, LinearMap.coe_mk, AddHom.coe_mk] using hp (p ∪ t) Finset.subset_union_left
    exact (congrArg (fun k ↦ a k v) h).symm.trans (by rw [map_mul, Module.End.mul_apply])

/-- On vectors fixed by a compact local unit, the enveloping action is the corresponding pure tensor. -/
theorem envelopingRepresentation_apply (u : 𝕌) (v : V) (s : Finset ι)
    (hs : a (j (1 ⊗ₜ[ℂ] e s)) v = v) :
    envelopingRepresentation D hD hfin P hP a ha u v = a (j (u ⊗ₜ[ℂ] e s)) v :=
  Eeq u v s hs

attribute [local irreducible] envelopingRepresentation tensorQuotient

/-- The ordered Hecke action factors through the enveloping and compact actions. -/
theorem envelopingRepresentation_compact (u : 𝕌) (f : ℛ) (v : V) :
    envelopingRepresentation D hD hfin P hP a ha u (a (j (1 ⊗ₜ[ℂ] f)) v) =
      a (j (u ⊗ₜ[ℂ] f)) v := by
  obtain ⟨s, hs⟩ := ha (a (j (1 ⊗ₜ[ℂ] f)) v)
  obtain ⟨p, hp⟩ := exists_mul_tmul_left D hD hfin P hP u 1 f
  have h := hs (s ∪ p) Finset.subset_union_left
  have hm : j (u ⊗ₜ[ℂ] e (s ∪ p)) * j (1 ⊗ₜ[ℂ] f) = j (u ⊗ₜ[ℂ] f) := by
    simpa only [tensorQuotient, LinearMap.coe_mk, AddHom.coe_mk, mul_one] using hp (s ∪ p) Finset.subset_union_right
  exact (envelopingRepresentation_apply D hD hfin P hP a ha u _ (s ∪ p) h).trans
    ((LinearMap.congr_fun (map_mul a (j (u ⊗ₜ[ℂ] e (s ∪ p))) (j (1 ⊗ₜ[ℂ] f))) v).symm.trans
      (congrArg (fun k ↦ a k v) hm))


/-- The reconstructed enveloping and compact actions have the same compact differential. -/
theorem reconstructed_compact_differential (Y : AlgebraicGroupLieAlgebra ℂ C) :
    envelopingRepresentation D hD hfin P hP a ha (UniversalEnvelopingAlgebra.ι ℂ (P.inclusion Y)) =
      (LinearMap.tensorComponent (tangentFunctional C Y)).comp
        (compactCoaction D hD hfin P hP a ha).coact := by
  apply LinearMap.ext
  intro v
  obtain ⟨s, hs⟩ := ha v
  have hv := hs s Finset.Subset.rfl
  let u := UniversalEnvelopingAlgebra.ι ℂ (P.inclusion Y)
  let f := tangentMultiply D Y (e s)
  let K := compactInclusion D hD hfin P hP
  have hL := envelopingRepresentation_apply D hD hfin P hP a ha u v s hv
  have hR := CompactHecke.rationalCoaction_component_of_fixed D hD hfin (a.comp K) ha
    (WithConv.toConv (tangentFunctional C Y)) f v s hv rfl
  have h : j (u ⊗ₜ[ℂ] e s) = j (1 ⊗ₜ[ℂ] f) := by
    simpa only [tensorQuotient, LinearMap.coe_mk, AddHom.coe_mk] using
      quotient_differential D hD hfin P hP Y (e s)
  exact hL.trans ((congrArg (fun k ↦ a k v) h).trans hR.symm)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (b : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ W)
  (hb : ∀ (w : W), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
    b (tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) w = w)

/-- Intertwiners of pair Hecke modules preserve the reconstructed enveloping action. -/
theorem envelopingRepresentation_natural (F : V →ₗ[ℂ] W)
    (hF : ∀ (k : algebra D hD hfin P hP) (v : V), F (a k v) = b k (F v))
    (u : 𝕌) :
    F.comp (envelopingRepresentation D hD hfin P hP a ha u) =
      (envelopingRepresentation D hD hfin P hP b hb u).comp F := by
  apply LinearMap.ext
  intro v
  obtain ⟨s, hs⟩ := ha v
  have hv := hs s Finset.Subset.rfl
  have hw : b (j (1 ⊗ₜ[ℂ] e s)) (F v) = F v :=
    (hF (j (1 ⊗ₜ[ℂ] e s)) v).symm.trans (congrArg F hv)
  exact (congrArg F (envelopingRepresentation_apply D hD hfin P hP a ha u v s hv)).trans
    ((hF (j (u ⊗ₜ[ℂ] e s)) v).trans
      (envelopingRepresentation_apply D hD hfin P hP b hb u (F v) s hw).symm)


end ClassicalFPP.PairHecke
