import ClassicalFPP.IntertwinerImageForm
import ClassicalFPP.LanglandsImageMultiplicity
import ClassicalFPP.FirstLevel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Representation Langlands.RealCoveringGroups
open scoped ComplexConjugate TensorProduct

namespace ClassicalFPP

variable {K V W J F : Type*} [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup J] [Module ℂ J] [AddCommGroup F] [Module ℂ F]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W} {η : Representation ℂ K J}

/-- The actual quotient map is the original intertwiner followed by the supplied image isomorphism. -/
def selectedImageProjection (A : ρ.IntertwiningMap σ) (e : A.range.toRepresentation.Equiv η) :
    ρ.IntertwiningMap η :=
  e.toIntertwiningMap.comp ⟨A.toLinearMap.rangeRestrict, fun k ↦ LinearMap.ext fun v ↦
    Subtype.ext (A.isIntertwining ρ σ k v)⟩

theorem selectedImageProjection_apply (A : ρ.IntertwiningMap σ)
    (e : A.range.toRepresentation.Equiv η) (v : V) :
    selectedImageProjection A e v = e (A.toLinearMap.rangeRestrict v) := rfl

theorem selectedImageProjection_surjective (A : ρ.IntertwiningMap σ)
    (e : A.range.toRepresentation.Equiv η) : Function.Surjective (selectedImageProjection A e) :=
  e.toLinearEquiv.surjective.comp A.toLinearMap.surjective_rangeRestrict

theorem selectedImageProjection_form (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (A : ρ.IntertwiningMap σ) (hs : (intertwiningForm B A.toLinearMap).IsSymm)
    (e : A.range.toRepresentation.Equiv η) (v w : V) :
    selectedImageForm B hB A.toLinearMap hs e.toLinearEquiv
      (selectedImageProjection A e v) (selectedImageProjection A e w) =
        intertwiningForm B A.toLinearMap v w := by
  change selectedImageForm B hB A.toLinearMap hs e.toLinearEquiv
    (e.toLinearEquiv (A.toLinearMap.rangeRestrict v))
      (e.toLinearEquiv (A.toLinearMap.rangeRestrict w)) = _
  exact selectedImageForm_apply B hB A.toLinearMap hs e.toLinearEquiv v w

theorem intertwiner_mem_isotypic (τ : Representation ℂ K F) (q : ρ.IntertwiningMap η)
    {v : V} (hv : v ∈ isotypic τ ρ) : q v ∈ isotypic τ η := by
  obtain ⟨t, rfl⟩ := hv
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (isotypic τ η).zero_mem
  | tmul f v => exact ⟨q.comp f ⊗ₜ[ℂ] v, rfl⟩
  | add x y hx hy => simpa only [map_add] using (isotypic τ η).add_mem hx hy

theorem occurs_source_of_selectedImage (τ : Representation ℂ K F)
    (A : ρ.IntertwiningMap σ) [IsSemisimpleRepresentation ρ]
    (e : A.range.toRepresentation.Equiv η) (hτ : Occurs τ η) : Occurs τ ρ := by
  obtain ⟨f, hf⟩ := hτ
  let E := selectedImageMultiplicityEquiv τ A e
  have hE : E f ≠ 0 := fun hz ↦ hf (E.injective (hz.trans (map_zero E).symm))
  obtain ⟨a, ha⟩ := (E f).property
  refine ⟨a, fun hz ↦ hE ?_⟩
  apply Subtype.ext
  rw [← ha, hz, map_zero]
  rfl

theorem occurs_selectedImage_of_nonzero_diagonal (τ : Representation ℂ K F)
    (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (A : ρ.IntertwiningMap σ)
    (e : A.range.toRepresentation.Equiv η) {v : V}
    (hv : v ∈ isotypic τ ρ) (hne : intertwiningForm B A.toLinearMap v v ≠ 0) :
    Occurs τ η := by
  by_contra hτ
  have hq := intertwiner_mem_isotypic τ (selectedImageProjection A e) hv
  rw [isotypic_eq_bot_of_absent hτ] at hq
  have hz : selectedImageProjection A e v = 0 := hq
  change e.toLinearEquiv (A.toLinearMap.rangeRestrict v) = 0 at hz
  exact selectedImage_nonzero_of_diagonal_ne_zero B A.toLinearMap e.toLinearEquiv hne
    hz

variable {ι : Type*} {U : ι → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]

theorem lowest_selectedImage_of_nonzero_diagonal
    (types : (i : ι) → Representation ℂ K (U i)) (cost : ι → ℝ)
    (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (A : ρ.IntertwiningMap σ)
    [IsSemisimpleRepresentation ρ] (e : A.range.toRepresentation.Equiv η)
    {i : ι} (hi : IsLowest types ρ cost i) {v : V} (hv : v ∈ isotypic (types i) ρ)
    (hne : intertwiningForm B A.toLinearMap v v ≠ 0) : IsLowest types η cost i :=
  ⟨occurs_selectedImage_of_nonzero_diagonal (types i) B A e hv hne,
    fun j hj ↦ hi.2 j (occurs_source_of_selectedImage (types j) A e hj)⟩

/-- Both signs pass to the independently specified irreducible quotient; the positive
lowest-type vector also proves that the same type remains lowest there. -/
theorem selectedImage_firstLevel_indefinite {P : Type*} [AddCommGroup P] [Module ℂ P]
    (types : (i : ι) → Representation ℂ K (U i)) (pRep : Representation ℂ K P)
    (cost : ι → ℝ) (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (A : ρ.IntertwiningMap σ) (hs : (intertwiningForm B A.toLinearMap).IsSymm)
    [IsSemisimpleRepresentation ρ] (e : A.range.toRepresentation.Equiv η)
    {i j : ι} (hi : IsLowest types ρ cost i) (hj : Occurs (types j) ((types i).tprod pRep))
    {v w : V} (hv : v ∈ isotypic (types i) ρ) (hw : w ∈ isotypic (types j) ρ)
    (hp : 0 < (intertwiningForm B A.toLinearMap v v).re)
    (hn : (intertwiningForm B A.toLinearMap w w).re < 0) :
    IndefiniteOn (selectedImageForm B hB A.toLinearMap hs e.toLinearEquiv)
      (firstLevel types η pRep cost) := by
  have hne : intertwiningForm B A.toLinearMap v v ≠ 0 := by
    intro hz
    simp only [hz, Complex.zero_re, lt_self_iff_false] at hp
  have hlow := lowest_selectedImage_of_nonzero_diagonal types cost B A e hi hv hne
  apply indefinite_firstLevel_of_witnesses types η pRep cost _ hlow hj
    (intertwiner_mem_isotypic (types i) (selectedImageProjection A e) hv)
    (intertwiner_mem_isotypic (types j) (selectedImageProjection A e) hw)
  · rw [selectedImageProjection_form]
    exact hp
  · rw [selectedImageProjection_form]
    exact hn

end ClassicalFPP
