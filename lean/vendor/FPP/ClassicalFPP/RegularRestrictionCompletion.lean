import ClassicalFPP.RegularLocalCompletion

noncomputable section

namespace ClassicalFPP.BalancedTensor

variable {A R J V : Type*} [DecidableEq J] [NonUnitalRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [NonUnitalRing R] [Module ℂ R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [AddCommGroup V] [Module ℂ V]
  (a : A →ₙₐ[ℂ] Module.End ℂ V) (i : R →ₙₐ[ℂ] A) (e : Finset J → R)
  (he : ∀ s t, s ⊆ t → e s * e t = e s)
  (hR : ∀ k : R, ∃ s, ∀ t, s ⊆ t → k * e t = k)
  (hA : ∀ k : A, ∃ s, ∀ t, s ⊆ t → k * i (e t) = k)

local notation "RHomA" => intertwiners (NonUnitalAlgHom.lmul ℂ A) a
local notation "RHomR" => intertwiners (NonUnitalAlgHom.lmul ℂ R) (a.comp i)

include he in
private theorem mappedUnit_mul (s t : Finset J) (hst : s ⊆ t) :
    i (e s) * i (e t) = i (e s) :=
  (map_mul i (e s) (e t)).symm.trans (congrArg i (he s t hst))

/-- If the larger algebra has right identities in the smaller algebra, restricting
regular-module homomorphisms to the smaller algebra is an isomorphism. -/
def regularRestrictionEquiv : RHomA ≃ₗ[ℂ] RHomR :=
  (regularLocalCompletionEquiv a (fun s ↦ i (e s)) (mappedUnit_mul i e he) hA).trans
    (regularLocalCompletionEquiv (a.comp i) e he hR).symm

@[simp] theorem regularRestrictionEquiv_apply (F : RHomA) (k : R) :
    (regularRestrictionEquiv a i e he hR hA F).val k = F.val (i k) := by
  obtain ⟨s, hs⟩ := hR k
  have hk := hs s (Finset.Subset.refl s)
  let v := regularLocalEvaluation a (fun t ↦ i (e t)) (mappedUnit_mul i e he) F
  change (regularLocalExtension (a.comp i) e hR v).val k = F.val (i k)
  have hik : i k * i (e s) = i k := (map_mul i k (e s)).symm.trans (congrArg i hk)
  exact (regularLocalExtension_apply (a.comp i) e hR v k s hk).trans
    ((F.property (i k) (i (e s))).symm.trans (congrArg F.val hik))

@[simp] theorem regularRestrictionEquiv_symm_apply (F : RHomR) (k : R) :
    ((regularRestrictionEquiv a i e he hR hA).symm F).val (i k) = F.val k := by
  let E := regularRestrictionEquiv a i e he hR hA
  exact (regularRestrictionEquiv_apply a i e he hR hA (E.symm F) k).symm.trans
    (congrArg (fun F : RHomR ↦ F.val k) (E.apply_symm_apply F))

end ClassicalFPP.BalancedTensor

