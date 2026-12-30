import ClassicalFPP.SectionFourCharacterTwistTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]

private abbrev explicitComoduleHom {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (dU : TauCeti.Comodule ℂ B U)
    (dV : TauCeti.Comodule ℂ B V) :=
  @Hom ℂ B U V _ _ _ _ _ _ dU _ _ dV

private abbrev twistedCoaction {U : Type*} [AddCommGroup U] [Module ℂ U]
    (c : GroupLike ℂ B) (dU : TauCeti.Comodule ℂ B U) : TauCeti.Comodule ℂ B U :=
  letI := dU
  RationalComodule.twist c

private abbrev explicitHomLinear {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (dU : TauCeti.Comodule ℂ B U)
    (dV : TauCeti.Comodule ℂ B V) : explicitComoduleHom dU dV → (U →ₗ[ℂ] V) :=
  @Hom.toLinearMap ℂ B U V _ _ _ _ _ _ dU _ _ dV

private theorem explicitHom_colinear {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (dU : TauCeti.Comodule ℂ B U)
    (dV : TauCeti.Comodule ℂ B V) (f : explicitComoduleHom dU dV) :
    (explicitHomLinear dU dV f).rTensor B ∘ₗ dU.coact =
      dV.coact ∘ₗ explicitHomLinear dU dV f :=
  @Hom.map_coact ℂ B U V _ _ _ _ _ _ dU _ _ dV f

/-- Simultaneous character twists give a linear equivalence on rational maps;
the underlying linear map is unchanged in both directions. -/
def characterTwistHomEquiv {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (c : GroupLike ℂ B)
    (dU : TauCeti.Comodule ℂ B U) (dV : TauCeti.Comodule ℂ B V) :
    explicitComoduleHom dU dV ≃ₗ[ℂ]
      explicitComoduleHom (twistedCoaction c dU) (twistedCoaction c dV) := by
  exact
    { toFun := fun f ↦ @Hom.mk ℂ B U V _ _ _ _ _ _ (twistedCoaction c dU)
        _ _ (twistedCoaction c dV) (explicitHomLinear dU dV f)
        (((characterTwist_colinear_iff c dU dV (explicitHomLinear dU dV f)).mpr
          (explicitHom_colinear dU dV f).symm).symm)
      invFun := fun f ↦ @Hom.mk ℂ B U V _ _ _ _ _ _ dU _ _ dV
        (explicitHomLinear (twistedCoaction c dU) (twistedCoaction c dV) f)
        (((characterTwist_colinear_iff c dU dV
          (explicitHomLinear (twistedCoaction c dU) (twistedCoaction c dV) f)).mp
          (explicitHom_colinear (twistedCoaction c dU) (twistedCoaction c dV) f).symm).symm)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- A character twist preserves simplicity of a rational representation. -/
theorem characterTwist_simple {U : Type*} [AddCommGroup U] [Module ℂ U]
    (c : GroupLike ℂ B) (d : TauCeti.Comodule ℂ B U)
    (hs : letI := d; Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ B U, S = ⊥ ∨ S = ⊤) :
    letI := d
    letI := RationalComodule.twist (V := U) c
    Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ B U, S = ⊥ ∨ S = ⊤ := by
  letI := d
  letI := RationalComodule.twist (V := U) c
  refine ⟨hs.1, ?_⟩
  intro S
  let W : Submodule ℂ U := S.carrier
  let i := W.subtype.rTensor B
  let inv := antipode ℂ (c : B)
  have hcomp : (RationalComodule.shift U inv).comp i =
      i.comp (RationalComodule.shift W inv) := by
    apply TensorProduct.ext'
    intro v b
    rfl
  have hcancel : (RationalComodule.shift U inv).comp
      (RationalComodule.shift U (c : B)) = LinearMap.id := by
    apply TensorProduct.ext'
    intro v b
    change v ⊗ₜ[ℂ] ((b * (c : B)) * inv) = v ⊗ₜ[ℂ] b
    rw [mul_assoc, c.isGroupLikeElem_val.mul_antipode_cancel, mul_one]
  have hcoact (v : U) (hv : v ∈ W) : d.coact v ∈ LinearMap.range i := by
    obtain ⟨w, hw⟩ := S.coact_mem' hv
    change i w = RationalComodule.shift U (c : B) (d.coact v) at hw
    refine ⟨RationalComodule.shift W inv w, ?_⟩
    change (i.comp (RationalComodule.shift W inv)) w = d.coact v
    rw [← hcomp, LinearMap.comp_apply, hw, ← LinearMap.comp_apply, hcancel, LinearMap.id_apply]
  have hW : W = ⊥ ∨ W = ⊤ := by
    letI := d
    let R : TauCeti.Subcomodule ℂ B U := TauCeti.Subcomodule.ofSubmodule W hcoact
    change R.toSubmodule = ⊥ ∨ R.toSubmodule = ⊤
    rcases hs.2 R with h | h
    · exact Or.inl (by rw [h, TauCeti.Subcomodule.bot_toSubmodule])
    · exact Or.inr (by rw [h, TauCeti.Subcomodule.top_toSubmodule])
  exact hW.imp TauCeti.Subcomodule.toSubmodule_eq_bot.mp
    TauCeti.Subcomodule.toSubmodule_eq_top.mp

/-- The corresponding irreducible compact Levi type after a character twist. -/
abbrev characterTwistLeviType (c : GroupLike ℂ B) (τ : LeviCompactType B) : LeviCompactType B where
  dim := τ.dim
  action := letI := τ.action; RationalComodule.twist c
  simple := characterTwist_simple c τ.action τ.simple

private theorem leviType_eq_of_actions {d : ℕ} {a b : TauCeti.Comodule ℂ B (Fin d → ℂ)}
    (h : a = b) {ha hb} : (LeviCompactType.mk d a ha) = LeviCompactType.mk d b hb := by
  cases h
  rfl

set_option maxHeartbeats 500000 in
/-- The inverse character recovers the original rational type on the same
vector space. -/
theorem characterTwistLeviType_cancel (c : GroupLike ℂ B) (τ : LeviCompactType B) :
    characterTwistLeviType c (characterTwistLeviType c⁻¹ τ) = τ := by
  have haction : (characterTwistLeviType c (characterTwistLeviType c⁻¹ τ)).action = τ.action := by
    apply TauCeti.Comodule.ext
    apply LinearMap.ext
    intro v
    change RationalComodule.shift _ (c : B)
      (RationalComodule.shift _ ((c⁻¹ : GroupLike ℂ B) : B) (τ.action.coact v)) = τ.action.coact v
    generalize τ.action.coact v = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v b =>
      change v ⊗ₜ[ℂ] ((b * (c⁻¹ : GroupLike ℂ B)) * (c : B)) = v ⊗ₜ[ℂ] b
      rw [mul_assoc, ← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one, mul_one]
  exact leviType_eq_of_actions haction

/-- Admissibility is preserved because twisting identifies the complete
multiplicity spaces of corresponding simple rational types. -/
theorem characterTwist_finiteMultiplicities {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : GroupLike ℂ B) (d : TauCeti.Comodule ℂ B V)
    (h : ∀ τ : LeviCompactType B, Module.Finite ℂ (explicitComoduleHom τ.action d)) :
    ∀ τ : LeviCompactType B, Module.Finite ℂ (explicitComoduleHom τ.action
      (twistedCoaction c d)) := by
  intro τ
  have e : characterTwistLeviType c (characterTwistLeviType c⁻¹ τ) = τ :=
    characterTwistLeviType_cancel c τ
  rw [← e]
  let σ := characterTwistLeviType c⁻¹ τ
  letI := h σ
  exact Module.Finite.equiv (characterTwistHomEquiv c σ.action d)

/-- A nonzero vector in a full rational isotypic subspace implies
occurrence of the corresponding irreducible compact type. -/
theorem leviType_occurs_of_mem_isotypic {V : Type u} [AddCommGroup V] [Module ℂ V]
    (τ : LeviCompactType B) (d : TauCeti.Comodule ℂ B V) {v : V}
    (hv : v ∈ τ.isotypic d) (hn : v ≠ 0) : τ.Occurs d := by
  classical
  by_contra h
  letI := τ.action
  letI := d
  have hbot : τ.isotypic d ≤ ⊥ := by
    apply iSup_le
    intro f
    have hf : f.toLinearMap = 0 := by
      by_contra hnz
      exact h ⟨f, hnz⟩
    rw [hf, LinearMap.range_zero]
  exact hn (by simpa using hbot hv)

/-- Occurrence of the prescribed type survives in the same twisted constituent. -/
theorem characterTwistLeviType_occurs_iff {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : GroupLike ℂ B) (τ : LeviCompactType B) (d : TauCeti.Comodule ℂ B V) :
    (characterTwistLeviType c τ).Occurs (letI := d; RationalComodule.twist (V := V) c) ↔ τ.Occurs d := by
  letI := τ.action
  letI := d
  let E := characterTwistHomEquiv c τ.action d
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨E.symm f, ?_⟩
    exact hf
  · rintro ⟨f, hf⟩
    refine ⟨E f, ?_⟩
    exact hf

/-- The whole prescribed isotypic subspace, including every multiplicity,
is unchanged as a subspace of the original vector space. -/
theorem characterTwistLeviType_isotypic {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : GroupLike ℂ B) (τ : LeviCompactType B) (d : TauCeti.Comodule ℂ B V) :
    (characterTwistLeviType c τ).isotypic (letI := d; RationalComodule.twist c) =
      τ.isotypic d := by
  letI := τ.action
  letI := d
  let E := characterTwistHomEquiv c τ.action d
  apply le_antisymm
  · refine iSup_le fun f ↦ ?_
    apply le_iSup_of_le (E.symm f)
    change LinearMap.range (explicitHomLinear (twistedCoaction c τ.action) (twistedCoaction c d) f) ≤
      LinearMap.range (explicitHomLinear (twistedCoaction c τ.action) (twistedCoaction c d) f)
    exact le_rfl
  · refine iSup_le fun f ↦ ?_
    apply le_iSup_of_le (E f)
    change LinearMap.range (explicitHomLinear τ.action d f) ≤ LinearMap.range (explicitHomLinear τ.action d f)
    exact le_rfl

end ClassicalFPP.SectionFour
