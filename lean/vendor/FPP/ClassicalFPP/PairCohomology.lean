import ClassicalFPP.PairSubquotients
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section

namespace ClassicalFPP.Representations.Cochain

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (J : Cochain.{u} P)

/-- Cycles with their induced Lie action and coaction. -/
def cycles (n : ℕ) : (J.term n).StableSubmodule :=
  stableKernel (J.intertwines n)

private def toCycles (n : ℕ) :
    let _ := (J.term n).coaction
    let _ := (J.cycles (n + 1)).asGK.coaction
    TauCeti.Comodule.Hom ℂ A (J.term n).V (J.cycles (n + 1)).asGK.V := by
  letI := (J.term n).coaction
  letI := (J.term (n + 1)).coaction
  let f := (toComoduleHom (J.intertwines n)).codRestrict (J.cycles (n + 1)).carrier
    (fun v ↦ LinearMap.congr_fun (J.square_zero n) v)
  letI := (J.cycles (n + 1)).asGK.coaction
  refine ⟨f.toLinearMap, ?_⟩
  change _ = (J.cycles (n + 1)).asGK.coact.comp f.toLinearMap
  unfold Representations.coact
  rw [StableSubmodule.coaction_asGK]
  exact f.map_coact

/-- Boundaries as a simultaneous Lie and rational submodule of the cycles. -/
def boundariesInCycles : (n : ℕ) → (J.cycles n).asGK.StableSubmodule
  | 0 => by
    letI := (J.cycles 0).asGK.coaction
    refine ⟨⊥, ?_⟩
    intro Y v hv
    have : v = 0 := TauCeti.Subcomodule.mem_bot.mp hv
    simp [this]
  | n + 1 => by
    letI := (J.term n).coaction
    letI := (J.cycles (n + 1)).asGK.coaction
    refine ⟨(J.toCycles n).range, ?_⟩
    intro Y v hv
    obtain ⟨w, rfl⟩ := TauCeti.Comodule.Hom.mem_range.mp hv
    apply TauCeti.Comodule.Hom.mem_range.mpr
    refine ⟨(J.term n).action Y w, Subtype.ext ?_⟩
    exact (J.intertwines n).1 Y w

theorem mem_boundariesInCycles_iff :
    ∀ (n : ℕ) (v : (J.cycles n).asGK.V),
      let _ := (J.cycles n).asGK.coaction
      v ∈ (J.boundariesInCycles n).carrier ↔ (J.cycles n).inclusion v ∈ J.boundaries n
  | 0, v => by
    let _ := (J.cycles 0).asGK.coaction
    change v ∈ (⊥ : TauCeti.Subcomodule ℂ A (J.cycles 0).asGK.V) ↔
      (J.cycles 0).inclusion v ∈ (⊥ : Submodule ℂ (J.term 0).V)
    rw [TauCeti.Subcomodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ Subtype.ext h⟩
  | n + 1, v => by
    let _ := (J.term n).coaction
    let _ := (J.cycles (n + 1)).asGK.coaction
    change v ∈ (J.toCycles n).range ↔ (J.cycles (n + 1)).inclusion v ∈ (J.d n).range
    rw [TauCeti.Comodule.Hom.mem_range, LinearMap.mem_range]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, congrArg ((J.cycles (n + 1)).inclusion) hw⟩,
      fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩

/-- The algebraic joint module of cocycles modulo coboundaries. -/
def cohomology (n : ℕ) : Representations.{u} P :=
  (J.boundariesInCycles n).quotientGK

/-- The explicit quotient realizes the cohomology in the relational definition. -/
theorem isCohomology_cohomology (n : ℕ) : J.IsCohomology n (J.cohomology n) := by
  let C := J.cycles n
  let B := J.boundariesInCycles n
  let _ := (J.term n).coaction
  let _ := (J.term (n + 1)).coaction
  let _ := C.asGK.coaction
  refine ⟨C.asGK, C.inclusion, B.projection, C.inclusion_intertwines,
    B.projection_intertwines, ?_, ?_, B.carrier.carrier.mkQ_surjective, ?_⟩
  · exact Subtype.val_injective
  · ext v
    change (∃ w : ↥C.carrier, (w : (J.term n).V) = v) ↔ J.d n v = 0
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.property, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩
  · ext v
    change B.carrier.carrier.mkQ v = 0 ↔ C.inclusion v ∈ J.boundaries n
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact J.mem_boundariesInCycles_iff n v

/-- Every realization of the cohomology of a fixed complex is isomorphic
to the explicit cocycle quotient by an equivariant linear equivalence. -/
theorem equiv_cohomology_of_isCohomology {n : ℕ} {X : Representations.{u} P} (h : J.IsCohomology n X) :
    ∃ E : X.V ≃ₗ[ℂ] (J.cohomology n).V, X.Intertwines (J.cohomology n) E.toLinearMap := by
  obtain ⟨Z, i, p, hi, hp, _, hir, hps, hpk⟩ := h
  let C := J.cycles n
  let B := J.boundariesInCycles n
  let _ := Z.coaction
  let _ := (J.term n).coaction
  let _ := (J.term (n + 1)).coaction
  let _ := C.asGK.coaction
  let _ := B.quotientGK.coaction
  let F₀ := (toComoduleHom hi).codRestrict C.carrier (fun v ↦ by
      have hm : i v ∈ i.range := LinearMap.mem_range_self i v
      rw [hir] at hm
      exact LinearMap.mem_ker.mp hm)
  let F : TauCeti.Comodule.Hom ℂ A Z.V C.asGK.V :=
    ⟨F₀.toLinearMap, by
      change _ = C.asGK.coact.comp F₀.toLinearMap
      unfold Representations.coact
      rw [C.coaction_asGK]
      exact F₀.map_coact⟩
  have hF (v : Z.V) : C.inclusion (F v) = i v := rfl
  have hFs : Function.Surjective F := by
    intro w
    have hm : C.inclusion w ∈ i.range := by
      rw [hir]
      exact w.property
    obtain ⟨v, hv⟩ := hm
    exact ⟨v, Subtype.ext hv⟩
  let a := B.projection.comp F.toLinearMap
  have has : Function.Surjective a := B.carrier.carrier.mkQ_surjective.comp hFs
  have ha : Z.Intertwines (J.cohomology n) a := by
    refine ⟨fun Y v ↦ ?_, ((toComoduleHom B.projection_intertwines).comp F).map_coact.symm⟩
    change B.projection (F (Z.action Y v)) =
      B.projection (C.asGK.action Y (F v))
    exact congrArg B.projection (Subtype.ext (hi.1 Y v))
  have hker : LinearMap.ker p = LinearMap.ker a := by
    rw [hpk]
    ext v
    change i v ∈ J.boundaries n ↔ B.projection (F v) = 0
    have hz : B.projection (F v) = 0 ↔ F v ∈ B.carrier :=
      Submodule.Quotient.mk_eq_zero B.carrier.carrier
    have hm := J.mem_boundariesInCycles_iff n (F v)
    change F v ∈ B.carrier ↔ C.inclusion (F v) ∈ J.boundaries n at hm
    rw [hz, hm, hF]
  let E := (p.quotKerEquivOfSurjective hps).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ a.quotKerEquivOfSurjective has
  have he (v : Z.V) : E (p v) = a v := by
    simp only [E, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  have he' : E.toLinearMap.comp p = a := LinearMap.ext he
  refine ⟨E, ?_, ?_⟩
  · intro Y x
    obtain ⟨v, rfl⟩ := hps x
    change E (X.action Y (p v)) = (J.cohomology n).action Y (E (p v))
    rw [← hp.1 Y v, he, he]
    exact ha.1 Y v
  · apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := hps x
    change (J.cohomology n).coact (E (p v)) =
      TensorProduct.map E.toLinearMap LinearMap.id (X.coact (p v))
    have hpv := LinearMap.congr_fun hp.2 v
    have hav := LinearMap.congr_fun ha.2 v
    simp only [LinearMap.comp_apply] at hpv hav
    rw [he, hpv, TensorProduct.map_map, he', LinearMap.id_comp]
    exact hav

end ClassicalFPP.Representations.Cochain
