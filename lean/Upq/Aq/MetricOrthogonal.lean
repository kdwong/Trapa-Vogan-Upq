import Upq.Aq.FiniteSeries
import Upq.FlagIntertwiners

/-! # Orthogonal complements in an admissible representation -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Pf
variable {p q : ℕ} {G : UnitaryPair p q}
  {X Y : Representations.{0} G.pair}
open Upq.Compact ComplexConjugate

private theorem separate {V : Type} [AddCommGroup V] [Module ℂ V] {S T : Submodule ℂ V}
    [FiniteDimensional ℂ T] (B : Sesqui V) (h : S < T) :
    ∃ v ∈ T, v ≠ 0 ∧ ∀ w ∈ S, B v w = 0 := by
  have := Submodule.finiteDimensional_of_le h.le
  let b := Module.finBasis ℂ S
  let f : T →ₗ[ℂ] Fin (Module.finrank ℂ S) → ℂ :=
    { toFun v := fun i ↦ conj (B v (b i))
      map_add' := by intros; ext1; simp
      map_smul' := by intros; ext1; simp }
  have hn : ¬ Function.Injective f := by
    intro hi
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    simp at hl
    exact (Submodule.finrank_lt_finrank_of_lt h).not_ge hl
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨v,hv,hne⟩ := hn
  have he : (B v).comp S.subtype = 0 := by
    apply b.ext
    intro i
    have hi : conj (B v (b i)) = 0 := congrFun hv i
    simpa using hi
  exact ⟨v,v.property,fun e ↦ hne (Subtype.ext e),fun w hw ↦ DFunLike.congr_fun he ⟨w,hw⟩⟩

theorem joint_stable (S : Subrepresentation X.obj.ρ) :
    G.StableLie X S.toSubmodule := by
  intro z v hv
  exact S.apply_mem_toSubmodule (FreeMonoid.of (.inr z)) hv

variable (hc : X.IsHarishChandra) (B : Sesqui X.V)
  (hk : ∀ k x y, B (atPoint (G.points k).ofConv X.coaction x)
    (atPoint (G.points k).ofConv X.coaction y) = B x y)

set_option backward.isDefEq.respectTransparency false in
include hc hk in
theorem strict_orthogonal (hp : ∀ v, v ≠ 0 → 0 < (B v v).re)
    {S T : Subrepresentation X.obj.ρ} (h : S < T) :
    T.toSubmodule.orthogonalBilin B.flip < S.toSubmodule.orthogonalBilin B.flip := by
  let R := G.resolution X hc
  have stable (A : Subrepresentation X.obj.ρ) : Stable (G.units X) A.toSubmodule :=
    fun _ _ _ v hv ↦ joint_stable A _ v hv
  have hh : ∃ μ, (S.toSubmodule ⊓ isotype (G.units X) μ) <
      T.toSubmodule ⊓ isotype (G.units X) μ := by
    by_contra! hn
    apply h.not_ge
    intro x hx
    obtain ⟨s,hs⟩ := R.expansion x
    rw [← hs s Subset.rfl]
    refine S.toSubmodule.sum_mem fun μ _ ↦ ?_
    have he := (inf_le_inf_right (isotype (G.units X) μ)
      (show S.toSubmodule ≤ T.toSubmodule from h.le)).eq_of_not_lt (hn μ)
    have ht : R.proj μ x ∈ T.toSubmodule ⊓ isotype (G.units X) μ :=
      ⟨R.natural μ _ (stable T) _ hx,R.mem μ x⟩
    rw [← he] at ht
    exact ht.1
  obtain ⟨μ,hμ⟩ := hh
  have hm : FiniteDimensional ℂ (isotype (G.units X) μ) := G.space_eq X hc μ ▸ G.finite_space X hc μ
  have : FiniteDimensional ℂ (T.toSubmodule ⊓ isotype (G.units X) μ :
      Submodule ℂ X.V) := by
    exact Module.Finite.of_injective (Submodule.inclusion
      (show T.toSubmodule ⊓ isotype (G.units X) μ ≤ isotype (G.units X) μ from inf_le_right))
      (Submodule.inclusion_injective _)
  obtain ⟨v,⟨hv,hv'⟩,hn,hB⟩ := separate B hμ
  refine ⟨fun _ e w hw ↦ e _ (h.le hw),fun e ↦ ?_⟩
  suffices v ∈ S.toSubmodule.orthogonalBilin B.flip from
    (hp v hn).ne (by rw [show B v v = 0 from e this v hv]; rfl)
  intro y hy
  obtain ⟨s,hs⟩ := R.expansion y
  rw [LinearMap.flip_apply,← hs s Subset.rfl,map_sum]
  apply sum_eq_zero
  intro ν _
  by_cases hν : μ = ν
  · subst ν
    exact hB _ ⟨R.natural μ _ (stable S) _ hy,R.mem μ _⟩
  let : IsEmpty (Representation.Equiv (pointRepresentation (G.rep μ).action)
      (pointRepresentation (G.rep ν).action)) := by
    refine ⟨fun f ↦ ?_⟩
    have he : G.space X ν = G.space X μ := G.point_isotypic_eq X
      (Representation.Equiv.mk f.toLinearEquiv fun k ↦ f.isIntertwining' (G.points k))
    rw [G.space_eq X hc,G.space_eq X hc] at he
    exact hn ((R.fixed μ v hv').symm.trans (R.other μ ν hν v (he.symm ▸ hv')))
  apply CompactType.isotypic_orthogonal_of_compactPoints (G.rep μ) (G.rep ν) X.coaction G.points
    G.separate G.continuous B hk
  · change v ∈ G.space X μ
    rwa [G.space_eq X hc]
  change R.proj ν y ∈ G.space X ν
  rw [G.space_eq X hc]
  exact R.mem ν y

open Picture

/-- Opposite parameters have mutually adjoint Lie actions. Finite
generation at the opposite parameter therefore bounds descending chains. -/
theorem finite_principal {T : Representations.{0} G.pair} {γ : Angular.Weight q}
    {C : Picture G T γ} {a : Axes p q} {P : InductionSpace G T} (h : C.CompactModel a P)
    (ν : Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    ∃ A, Series G (P.member (ordered ν σ)) A := by
  let M := P.member (ordered ν σ)
  let N := P.member (ordered (-ν) σ)
  have hK (k : G.K) (x y : M.V) :
      C.metric (atPoint (G.points k).ofConv M.coaction x)
        (atPoint (G.points k).ofConv M.coaction y) = C.metric x y := by
    have he := h.metric (G.points k) x y
    rw [G.real] at he
    rw [show M.coaction = T.coaction from P.coaction _]
    exact he
  let D (S : Subrepresentation M.obj.ρ) : Subrepresentation N.obj.ρ :=
    CompactProduct.jointSubspace G (X := N) (S.toSubmodule.orthogonalBilin C.metric.flip) (by
      intro z v hv x hx
      change C.metric (P.lie (ordered (-ν) σ) z v) x = 0
      refine (h.opposite (-ν) σ z v x).trans ?_
      rw [neg_neg]
      exact hv _ (S.toSubmodule.neg_mem (joint_stable S _ x hx)))
  apply series_of_artinian (h.hc ν σ)
  exact Subrelation.wf (fun {S T} hst ↦ strict_orthogonal (h.hc ν σ) C.metric hK C.positive hst)
    (InvImage.wf D (noetherian (h.hc (-ν) σ)))

end Upq.Aq.Pf
end
