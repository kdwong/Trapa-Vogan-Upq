import ClassicalFPP.HeckeLieInclusion
import ClassicalFPP.PairHeckeModule
import ClassicalFPP.ParabolicInflation

noncomputable section

open TauCeti.Comodule
open scoped DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g h : Type*} {V W : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (j : h →ₗ⁅ℂ⁆ g)
  (hco : (j.toLinearMap.rTensor C).comp Q.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
  (hinc : j.comp Q.inclusion = P.inclusion)
  (a : algebra D hD hfin Q hQ →ₙₐ[ℂ] Module.End ℂ V)
  (b : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ W)
  (ha : ∀ v : V, ∃ s : Finset ι, ∀ t, s ⊆ t →
    a (tensorQuotient D hD hfin Q hQ (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) v = v)
  (hb : ∀ w : W, ∃ s : Finset ι, ∀ t, s ⊆ t →
    b (tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) w = w)

local notation "I" => lieInclusion D hD hfin hP hQ j hco hinc
local notation "q" => tensorQuotient D hD hfin P hP
local notation "q₀" => tensorQuotient D hD hfin Q hQ
local notation "θ" => compactTensorQuotient D hD hfin P hP
local notation "θ₀" => compactTensorQuotient D hD hfin Q hQ
local notation "E" => envelopingRepresentation D hD hfin P hP b hb
local notation "E₀" => envelopingRepresentation D hD hfin Q hQ a ha

set_option maxHeartbeats 950000 in
/-- An intertwiner for Hecke algebras along Lie inclusion intertwines the
recovered pair actions after restricting the Lie algebra. -/
theorem recoverGKModule_intertwines_lieInclusion (F : V →ₗ[ℂ] W)
    (hF : ∀ k v, F (a k v) = b (I k) (F v)) :
    (recoverGKModule D hD hfin Q hQ a ha).Intertwines
      (Representations.inflate j hinc hco (recoverGKModule D hD hfin P hP b hb)) F := by
  have hc (f : CompactHecke.algebra D) (v : V) : F (a (θ₀ f) v) = b (θ f) (F v) :=
    (hF (θ₀ f) v).trans (congrArg (fun k : algebra D hD hfin P hP ↦ b k (F v))
      (lieInclusion_compactTensorQuotient D hD hfin hP hQ j hco hinc f))
  constructor
  · intro x v
    obtain ⟨s, hs⟩ := ha v
    let f := CompactHecke.localUnit D hD s
    have hv : a (θ₀ f) v = v := hs s le_rfl
    have hw : b (θ f) (F v) = F v := (hc f v).symm.trans (congrArg F hv)
    let u := UniversalEnvelopingAlgebra.ι ℂ x
    let u' := UniversalEnvelopingAlgebra.ι ℂ (j x)
    have hi : I (q₀ (u ⊗ₜ[ℂ] f)) = q (u' ⊗ₜ[ℂ] f) :=
      (lieInclusion_tensorQuotient_tmul D hD hfin hP hQ j hco hinc u f).trans
        (congrArg (fun z ↦ q (z ⊗ₜ[ℂ] f)) (TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ j x))
    change F (E₀ u v) = E u' (F v)
    calc
      _ = F (a (q₀ (u ⊗ₜ[ℂ] f)) v) := congrArg F
        ((congrArg (E₀ u) hv.symm).trans
          (envelopingRepresentation_compact D hD hfin Q hQ a ha u f v))
      _ = b (I (q₀ (u ⊗ₜ[ℂ] f))) (F v) := hF (q₀ (u ⊗ₜ[ℂ] f)) v
      _ = b (q (u' ⊗ₜ[ℂ] f)) (F v) :=
        congrArg (fun k : algebra D hD hfin P hP ↦ b k (F v)) hi
      _ = _ := ((congrArg (E u') hw.symm).trans
        (envelopingRepresentation_compact D hD hfin P hP b hb u' f (F v))).symm
  · rw [Representations.inflate_coact]
    unfold Representations.coact
    rw [recoverGKModule_coaction, recoverGKModule_coaction]
    exact CompactHecke.rationalCoaction_natural D hD hfin
      (a.comp (compactInclusion D hD hfin Q hQ)) ha
      (b.comp (compactInclusion D hD hfin P hP)) hb F hc

end ClassicalFPP.PairHecke
