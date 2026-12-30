import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalComoduleExact

/-! Admissibility for all finite sources by left exactness in the first variable. -/
noncomputable section
open TauCeti.Comodule TauCeti.Subcomodule
namespace ClassicalFPP.RationalComodule

variable {A V T W : Type*} [CommRing A] [Bialgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup W] [Module ℂ W]

local instance [TauCeti.Comodule ℂ A T] [TauCeti.Comodule ℂ A V] :
    AddCommGroup (Hom ℂ A T V) := Module.addCommMonoidToAddCommGroup ℂ

private def pullHom (V : Type*) [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A T] [TauCeti.Comodule ℂ A W]
    (j : Hom ℂ A T W) : Hom ℂ A W V →ₗ[ℂ] Hom ℂ A T V where
  toFun f := f.comp j
  map_add' _ _ := Hom.ext fun _ ↦ rfl
  map_smul' _ _ := Hom.ext fun _ ↦ rfl

set_option backward.isDefEq.respectTransparency false in
/-- It suffices that maps from a subcomodule and from its quotient have finite
multiplicity. There is no splitting assumption. -/
theorem finite_hom_of_sub_and_quotient [TauCeti.Comodule ℂ A T] [TauCeti.Comodule ℂ A V]
    (S : TauCeti.Subcomodule ℂ A T) [Module.Finite ℂ (Hom ℂ A S V)]
    (hQ : letI := quotient S
      Module.Finite ℂ (Hom ℂ A (T ⧸ S.carrier) V)) :
    Module.Finite ℂ (Hom ℂ A T V) := by
  let _ := quotient S
  let R := pullHom V S.subtype
  let q := quotientMap S
  let L := pullHom V q
  let _ : AddCommGroup R.range := Module.addCommMonoidToAddCommGroup ℂ
  refine Module.Finite.of_exact (P := ↥R.range) (f := L) (g := R.rangeRestrict) ?_
    R.surjective_rangeRestrict
  apply LinearMap.exact_of_comp_eq_zero_of_ker_le_range
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Hom.ext
    intro s
    change f.toLinearMap (S.carrier.mkQ s.val) = 0
    rw [show S.carrier.mkQ s.val = 0 from (Submodule.Quotient.mk_eq_zero _).mpr s.prop, map_zero]
  · intro f hf
    have he : R f = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    have hker : S.carrier ≤ f.toLinearMap.ker := by
      intro s hs
      apply LinearMap.mem_ker.mpr
      exact congrArg (fun a : Hom ℂ A S V ↦ a ⟨s, hs⟩) he
    let g := S.carrier.liftQ f.toLinearMap hker
    have hg : g.rTensor A ∘ₗ (quotient S).coact =
        TauCeti.Comodule.coact ∘ₗ g := by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := S.carrier.mkQ_surjective y
      change g.rTensor A ((quotient S).coact (q x)) = TauCeti.Comodule.coact (f x)
      rw [← q.map_coact_apply x, LinearMap.rTensor_def, TensorProduct.map_map]
      exact f.map_coact_apply x
    exact ⟨⟨g, hg⟩, Hom.ext fun _ ↦ rfl⟩

variable (c : TauCeti.Comodule ℂ A V)
  (h : ∀ (n : ℕ) (d : TauCeti.Comodule ℂ A (Fin n → ℂ)), letI := d; letI := c
    (Nontrivial (Fin n → ℂ) ∧ ∀ S : TauCeti.Subcomodule ℂ A (Fin n → ℂ), S = ⊥ ∨ S = ⊤) →
      Module.Finite ℂ (Hom ℂ A (Fin n → ℂ) V))

include h in
/-- Changing basis suffices to pass from coordinate tests to arbitrary simple sources. -/
theorem finite_hom_simple [Module.Finite ℂ T] [Nontrivial T] (e : TauCeti.Comodule ℂ A T)
    (hs : letI := e; ∀ S : TauCeti.Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤) :
    letI := e; letI := c; Module.Finite ℂ (Hom ℂ A T V) := by
  let _ := c
  let _ := e
  let n := Module.finrank ℂ T
  let E : (Fin n → ℂ) ≃ₗ[ℂ] T := (Module.finBasis ℂ T).equivFun.symm
  let d := transport e E
  let _ := d
  let f := transportHom e E
  have hd (S : TauCeti.Subcomodule ℂ A (Fin n → ℂ)) : S = ⊥ ∨ S = ⊤ := by
    rcases hs (S.map f) with hb | ht
    · left
      apply le_antisymm _ bot_le
      intro t ht
      have he := mem_map_of_mem f ht
      rw [hb, mem_bot] at he
      exact mem_bot.mpr (E.injective (he.trans (E.map_zero).symm))
    · right
      apply le_antisymm le_top
      intro t _
      have he : f t ∈ S.map f := ht ▸ mem_top (f t)
      obtain ⟨t', ht', he'⟩ := mem_map.mp he
      exact E.injective he' ▸ ht'
  let _ := h n d ⟨E.toEquiv.nontrivial, hd⟩
  apply Module.Finite.of_injective (pullHom V f)
  intro a b hab
  apply Hom.ext
  intro t
  obtain ⟨w, rfl⟩ := E.surjective t
  exact congrArg (fun z : Hom ℂ A (Fin n → ℂ) V ↦ z w) hab

universe u
include h in
/-- Multiplicities for all finite sources are finite as soon as those of simple
sources are finite. The statement is valid for any commutative bialgebra. -/
theorem finite_hom_finite_source (M : Type u) [AddCommGroup M] [Module ℂ M]
    [Module.Finite ℂ M] (e : TauCeti.Comodule ℂ A M) :
    letI := e; letI := c; Module.Finite ℂ (Hom ℂ A M V) := by
  classical
  suffices H : ∀ (n : ℕ) (U : Type u) [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U],
      Module.finrank ℂ U = n → ∀ d : TauCeti.Comodule ℂ A U,
        letI := d; letI := c; Module.Finite ℂ (Hom ℂ A U V) from H _ M rfl e
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ _ hn d
    let _ := d
    let _ := c
    rcases subsingleton_or_nontrivial U with hU | hU
    · let _ : Subsingleton (Hom ℂ A U V) := ⟨fun f g ↦ Hom.ext fun x ↦ by
        rw [Subsingleton.elim x 0]
        exact (f.toLinearMap.map_zero).trans (g.toLinearMap.map_zero).symm⟩
      infer_instance
    by_cases hs : ∀ S : TauCeti.Subcomodule ℂ A U, S = ⊥ ∨ S = ⊤
    · exact finite_hom_simple c h d hs
    push Not at hs
    obtain ⟨S, hb, ht⟩ := hs
    have hlt : Module.finrank ℂ S.carrier < n :=
      hn ▸ Submodule.finrank_lt (fun e ↦ ht (toSubmodule_eq_top.mp e))
    have hq : Module.finrank ℂ (U ⧸ S.carrier) < n := by
      have hp := Submodule.finrank_lt_finrank_of_lt
        (bot_lt_iff_ne_bot.mpr (show S.carrier ≠ ⊥ from fun e ↦ hb (toSubmodule_eq_bot.mp e)))
      rw [finrank_bot] at hp
      have he := S.carrier.finrank_quotient_add_finrank
      omega
    let _ : Module.Finite ℂ S := inferInstanceAs (Module.Finite ℂ S.carrier)
    let _ : Module.Finite ℂ (Hom ℂ A S V) := ih _ hlt S rfl S.instComodule
    exact finite_hom_of_sub_and_quotient S (ih _ hq (U ⧸ S.carrier) rfl (quotient S))

end ClassicalFPP.RationalComodule
