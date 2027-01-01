import Upq.Aq.FactorFamily
import SharedGK.Subquotients.SubquotientCriterion

/-! # Subquotients detected on the factors of a Levi subgroup -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Function
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks.Factors
open Representations
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  {W Z : Representations.{0} P.pair} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The common graph of an inclusion and a quotient is stable under
the indicated Lie algebra elements. -/
def stableGraph (a : V →ₗ[ℂ] W.V) (b : V →ₗ[ℂ] Z.V) : Submodule ℂ P.levi where
  carrier := {x | ∀ v, ∃ t, a t = W.action x (a v) ∧ b t = Z.action x (b v)}
  zero_mem' := fun v ↦ ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy v
    obtain ⟨s,hs,hs'⟩ := hx v
    obtain ⟨t,ht,ht'⟩ := hy v
    exact ⟨s+t,by simp [hs,hs',ht,ht']⟩
  smul_mem' := by
    intro c x hx v
    obtain ⟨s,hs,hs'⟩ := hx v
    exact ⟨c • s,by simp [hs,hs']⟩

variable (F : Factors P)

theorem subquotient_of_units (a : V →ₗ[ℂ] W.V) (b : V →ₗ[ℂ] Z.V)
    (ha : Injective a) (hb : ∃ v, b v ≠ 0) (hi : Z.IsIrreducible)
    (h : ∀ i j v, ∃ t, a t = F.large W i j (a v) ∧ b t = F.large Z i j (b v)) :
    Z.IsSubquotient W := by
  have he (x : P.levi) : x ∈ stableGraph a b := by
    rw [P.as_sum x]
    apply Submodule.sum_mem
    intro r _
    apply Submodule.sum_mem
    intro s _
    apply Submodule.smul_mem
    rw [Parabolic.matrixUnit]
    split
    next hrs =>
      let i := P.layout.block r
      obtain ⟨u,hu⟩ := ((F.u i).range r).mpr rfl
      obtain ⟨v,hv⟩ := ((F.u i).range s).mpr hrs.symm
      have ht : P.unitAt ((F.u i).member u |>.trans ((F.u i).member v).symm) =
          P.unitAt hrs := by congr
      rw [← ht]
      exact h i (u,v)
    exact Submodule.zero_mem _
  have hc : ConnectedPair P.pair := P.realized.connected
  let S := hc.stable W a.range (by
    rintro x _ ⟨v,rfl⟩
    obtain ⟨u,hu,_⟩ := he x v
    exact ⟨u,hu⟩)
  let e : V ≃ₗ[ℂ] S.asGK.V := LinearEquiv.ofInjective a ha
  let q := b.comp e.symm.toLinearMap
  have hq : S.asGK.Intertwines Z q := by
    apply hc.intertwines
    intro x w
    obtain ⟨v,rfl⟩ := e.surjective w
    obtain ⟨t,ht,ht'⟩ := he x v
    have h' : e t = S.asGK.action x (e v) := Subtype.ext ht
    simp only [q,← h',LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply,ht']
  let f := ofMap q hq
  refine ⟨S.asGK,ofMap S.inclusion (hc.intertwines _ (fun _ _ ↦ rfl)),f,
    Subtype.val_injective,hi.surjective f ?_⟩
  obtain ⟨v,hv⟩ := hb
  intro hf
  have hz : q (e v) = 0 := by
    change linearMap f _ = _
    rw [hf,linearMap_zero,LinearMap.zero_apply]
  exact hv (by simpa [q] using hz)

end Upq.Aq.Blocks.Factors
end
