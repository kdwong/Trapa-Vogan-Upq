import Upq.Aq.ScalarCoordinate

/-! # Finiteness on compact types and the enveloping algebra -/

noncomputable section
open ClassicalFPP TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
namespace Upq.Aq.Multiplicities
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B g W : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {L : GKCoordinates B g} [L.Presentation] {V : Representations.{0} L}
  [AddCommGroup W] [Module ℂ W]

section
def FiniteOnTypes (V : Representations.{0} L) (e : V.V →ₗ[ℂ] W) : Prop :=
  let := V.coaction
  ∀ (T : Type) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T] (c : TauCeti.Comodule ℂ B T),
    letI := c
    ∃ S : Submodule ℂ W, Module.Finite ℂ S ∧ ∀ (f : Hom ℂ B T V.V) t, e (f t) ∈ S

/-- A finite rational source has finite multiplicity whenever every image
embeds in the same finite-dimensional space of evaluations. -/
theorem FiniteOnTypes.finite {e : V.V →ₗ[ℂ] W} (he : FiniteOnTypes V e)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ B Y]
    (i : Y →ₗ[ℂ] W) (hi : Function.Injective i)
    (T : Type) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T] (c : TauCeti.Comodule ℂ B T)
    (hlift : letI := c
      letI := V.coaction
      ∀ f : Hom ℂ B T Y, ∃ g : Hom ℂ B T V.V, ∀ t, i (f t) = e (g t)) :
    letI := c
    Module.Finite ℂ (Hom ℂ B T Y) := by
  let := c
  let := V.coaction
  obtain ⟨S,hS,h⟩ := he T c
  have hmem (f : Hom ℂ B T Y) (t : T) : i (f t) ∈ S := by
    obtain ⟨g,hg⟩ := hlift f
    rw [hg]
    exact h g t
  let F : Hom ℂ B T Y →ₗ[ℂ] T →ₗ[ℂ] S :=
    { toFun := fun f ↦ (i.comp f.toLinearMap).codRestrict S (hmem f)
      map_add' := fun f g ↦ LinearMap.ext fun t ↦ Subtype.ext (map_add i (f t) (g t))
      map_smul' := fun r f ↦ LinearMap.ext fun t ↦ Subtype.ext (map_smul i r (f t)) }
  exact Module.Finite.of_injective F fun f g hfg ↦
    Hom.ext fun t ↦ hi (congrArg Subtype.val (LinearMap.congr_fun hfg t))
end

section
/-! ## Admissibility of a coinduced module

Evaluation at the unit need not be onto. Its image is a parabolic
submodule, and coinduction from this image contains the given module. -/

open RationalCoinduction CategoryTheory
set_option quotPrecheck false

variable [FiniteDimensional ℂ g] (r : LieSubalgebra ℂ g)
  {Q : GKCoordinates B r} [Q.Presentation] (Z : Representations.{0} Q)
  (hP : EnvelopingCoaction.PreservesBracket L.adjoint)

local notation "𝕄" => RationalCoinduction.coinduced.{0,0,0} r Z hP
local notation "ev" => RationalCoinduction.evaluation.{0,0,0} r Z hP

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem coinduced (hB : AlgebraicPointsSeparate B)
    {ι : Type} [Finite ι] {N : Submodule ℂ g} (hc : IsCompl N r.toSubmodule)
    (b : Module.Basis ι ℂ N) (wt : ι → ℂ) (x : r)
    (hb : ∀ i, ⁅x.val,(b i).val⁆ = wt i • (b i).val)
    (hw : ∀ i, (wt i).re ≤ -1)
    (s : ℂ) (hs : ∀ v, Z.action x v = s • v)
    (d : AlgebraicGroupLieAlgebra ℂ B) (hd : L.inclusion d = x.val)
    (he : FiniteOnTypes (𝕄) (ev)) : FiniteTypeMultiplicities (𝕄).coaction := by
  let := (𝕄).coaction
  let := Z.coaction
  have h := inducingEvaluation_intertwines r Z hP
  let c : Hom ℂ B (𝕄).V Z.V := ⟨ev, h.2.symm⟩
  let S : Z.StableSubmodule := ⟨c.range, by
    intro y v hv
    obtain ⟨w,rfl⟩ := Hom.mem_range.mp hv
    exact Hom.mem_range.mpr ⟨(𝕄).action y.val w, h.1 y w⟩⟩
  let q := c.codRestrict c.range c.mem_range_self
  have hq : Function.Surjective q := fun v ↦
    (Hom.mem_range.mp v.property).imp fun _ h ↦ Subtype.ext h
  have hq' : Representations.IntertwinesRestriction r.incl LinearMap.id (𝕄) S.asGK
      q.toLinearMap := by
    refine ⟨fun y w ↦ Subtype.ext (h.1 y w), ?_⟩
    unfold Representations.coact
    rw [S.coaction_asGK]
    exact q.map_coact.symm
  obtain ⟨F,hF,hE⟩ := exists_lift_with_enveloping_evaluation r S.asGK hP (𝕄) _ hq'
  have hinj : Function.Injective F := by
    intro v w hvw
    apply toEnveloping_injective r Z hP
    apply LinearMap.ext
    intro a
    have ha := (hE a v).symm.trans (by rw [hvw,hE])
    exact (inducingEvaluation_enveloping_action r Z hP a v).symm.trans
      ((congrArg S.inclusion ha).trans (inducingEvaluation_enveloping_action r Z hP a w))
  have hred : IsLinearlyReductive.{0} B := (inferInstance : L.Presentation).linearReductivity
  refine Representations.admissible_of_subquotient hred
    (M := RationalCoinduction.coinduced r S.asGK hP)
    ⟨(𝕄), Representations.ofMap F hF, 𝟙 _, hinj, Function.surjective_id⟩ ?_
  let := S.asGK.coaction
  let p : Hom ℂ B (𝕄).V S.asGK.V := ⟨q.toLinearMap,hq'.2.symm⟩
  intro m t _
  let := t
  exact finite_compactHom_of_graded_coinduction r S.asGK hP hB hc b wt x hb
    (fun i ↦ by linarith [hw i]) d hd s (fun v ↦ Subtype.ext (hs (S.inclusion v)))
    (by
      intro T _ _ _ ct
      let := ct
      apply he.finite S.inclusion Subtype.val_injective T ct
      intro f
      obtain ⟨g,rfl⟩ := postcompose_surjective (U := T) hred p hq f
      exact ⟨g,fun _ ↦ rfl⟩) (Fin m → ℂ)
end

end Upq.Aq.Multiplicities

end
