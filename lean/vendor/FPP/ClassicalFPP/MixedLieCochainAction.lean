import ClassicalFPP.ExteriorTangent
import ClassicalFPP.MixedLieCochain

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W N T V : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]

theorem cochainAction_exterior_apply (E : Module.End ℂ V) (D : Module.End ℂ W)
    (a : ℕ) (f : Cochain W V a) (z : ⋀[ℂ]^a W) :
    exteriorPower.alternatingMapLinearEquiv (cochainAction E D a f) z =
      E (exteriorPower.alternatingMapLinearEquiv f z) -
        exteriorPower.alternatingMapLinearEquiv f (exteriorAction D a z) := by
  let F := exteriorPower.alternatingMapLinearEquiv f
  have h : exteriorPower.alternatingMapLinearEquiv (cochainAction E D a f) =
      E.comp F - F.comp (exteriorAction D a) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, cochainAction,
      LinearMap.sub_apply, LinearMap.compAlternatingMapₗ_apply, LinearMap.compAlternatingMap_apply,
      AlternatingMap.sub_apply, LinearMap.comp_apply, argumentAction_apply, F, exteriorAction_apply, map_sum]
  exact LinearMap.congr_fun h z

/-- The action on exterior-power homomorphisms is the coefficient action
minus precomposition with the infinitesimal action on the exterior argument. -/
def exteriorHomAction (E : Module.End ℂ V) (B : Module.End ℂ T) (c : ℕ) :
    Module.End ℂ ((⋀[ℂ]^c T) →ₗ[ℂ] V) :=
  LinearMap.llcomp ℂ (⋀[ℂ]^c T) V V E -
    (LinearMap.llcomp ℂ (⋀[ℂ]^c T) (⋀[ℂ]^c T) V).flip (exteriorAction B c)

private theorem exteriorHomAction_apply (E : Module.End ℂ V) (B : Module.End ℂ T) (c : ℕ)
    (h : (⋀[ℂ]^c T) →ₗ[ℂ] V) (y : ⋀[ℂ]^c T) :
    exteriorHomAction E B c h y = E (h y) - h (exteriorAction B c y) := rfl

/-- Mixed restriction commutes with the infinitesimal cochain action when the
endomorphism preserves the two blocks. -/
theorem mixedCochainRestriction_cochainAction (i : N →ₗ[ℂ] W) (j : T →ₗ[ℂ] W)
    (E : Module.End ℂ V) (D : Module.End ℂ W) (A : Module.End ℂ N) (B : Module.End ℂ T)
    (hi : ∀ x, i (A x) = D (i x)) (hj : ∀ y, j (B y) = D (j y))
    (a c : ℕ) (f : Cochain W V (a + c)) :
    mixedCochainRestriction i j a c (cochainAction E D (a + c) f) =
      cochainAction (exteriorHomAction E B c) A a (mixedCochainRestriction i j a c f) := by
  apply exteriorPower.alternatingMapLinearEquiv.injective
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [mixedCochainRestriction_exterior_apply, cochainAction_exterior_apply,
    cochainAction_exterior_apply, exteriorAction_wedgeProduct]
  rw [← exteriorAction_natural i A D hi, ← exteriorAction_natural j B D hj]
  simp only [LinearMap.sub_apply, exteriorHomAction_apply, mixedCochainRestriction_exterior_apply,
    map_add]
  abel

private theorem mixedCochainRestriction_argumentAction_eq_zero
    (i : N →ₗ[ℂ] W) (j : T →ₗ[ℂ] W) (D : Module.End ℂ W) (L : Submodule ℂ W)
    (hi : ∀ x, i x ∈ L) (hDi : ∀ x, D (i x) = 0) (hDj : ∀ y, D (j y) ∈ L)
    (a c : ℕ) {f : Cochain W V (a + c)} (hf : f ∈ transverseCochainFiltration L (a + c) c) :
    mixedCochainRestriction i j a c (argumentAction D (a + c) f) = 0 := by
  classical
  apply AlternatingMap.ext
  intro v
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  change mixedCochainRestriction i j a c (argumentAction D (a + c) f) v
    (exteriorPower.ιMulti ℂ c w) = 0
  rw [mixedCochainRestriction_apply, argumentAction_apply, Fin.sum_univ_add]
  calc
    _ = (0 : V) + 0 := by
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_eq_zero
        intro k _
        rw [Fin.append_left]
        change f (Function.update _ _ (D (i (v k)))) = 0
        rw [hDi, f.map_update_zero]
      · apply Finset.sum_eq_zero
        intro k _
        rw [Fin.append_right, update_append_right]
        apply hf
        rw [outsideCount_append_of_mem L (i ∘ v) _ (fun k ↦ hi (v k))]
        apply outsideCount_lt_length_of_mem L _ k
        rw [Function.update_self]
        exact hDj (w k)
    _ = _ := zero_add _

/-- An endomorphism may be replaced by its action on the two blocks in the
successive quotient, if the difference maps transverse arguments into the
filtered subspace and vanishes on the first block. -/
theorem mixedCochainRestriction_filtered_cochainAction
    (i : N →ₗ[ℂ] W) (j : T →ₗ[ℂ] W) (E : Module.End ℂ V)
    (D D₀ : Module.End ℂ W) (A : Module.End ℂ N) (B : Module.End ℂ T)
    (L : Submodule ℂ W) (hL : ∀ x, i x ∈ L)
    (hi : ∀ x, i (A x) = D₀ (i x)) (hj : ∀ y, j (B y) = D₀ (j y))
    (hDi : ∀ x, (D - D₀) (i x) = 0) (hDj : ∀ y, (D - D₀) (j y) ∈ L)
    (a c : ℕ) {f : Cochain W V (a + c)} (hf : f ∈ transverseCochainFiltration L (a + c) c) :
    mixedCochainRestriction i j a c (cochainAction E D (a + c) f) =
      cochainAction (exteriorHomAction E B c) A a (mixedCochainRestriction i j a c f) := by
  have h : argumentAction (D - D₀) (a + c) f =
      argumentAction D (a + c) f - argumentAction D₀ (a + c) f := by
    classical
    apply AlternatingMap.ext
    intro v
    simp only [argumentAction_apply, AlternatingMap.sub_apply, LinearMap.sub_apply,
      f.map_update_sub, Finset.sum_sub_distrib]
  have hD : cochainAction E D (a + c) f =
      cochainAction E D₀ (a + c) f - argumentAction (D - D₀) (a + c) f := by
    rw [h]
    simp only [cochainAction, LinearMap.sub_apply]
    abel
  rw [hD, map_sub, mixedCochainRestriction_argumentAction_eq_zero i j (D - D₀) L hL hDi hDj a c hf,
    sub_zero, mixedCochainRestriction_cochainAction i j E D₀ A B hi hj]

/-- If the second block is lifted from the quotient, its action in the
successive quotient is the action induced on the quotient space. -/
theorem mixedCochainRestriction_quotient_cochainAction
    (L : Submodule ℂ W) (i : N →ₗ[ℂ] W) (j : (W ⧸ L) →ₗ[ℂ] W)
    (hL : ∀ x, i x ∈ L) (hj : ∀ y, L.mkQ (j y) = y)
    (E : Module.End ℂ V) (D : Module.End ℂ W) (A : Module.End ℂ N)
    (B : Module.End ℂ (W ⧸ L)) (hi : ∀ x, i (A x) = D (i x))
    (hB : ∀ y, L.mkQ (D y) = B (L.mkQ y))
    (a c : ℕ) {f : Cochain W V (a + c)} (hf : f ∈ transverseCochainFiltration L (a + c) c) :
    mixedCochainRestriction i j a c (cochainAction E D (a + c) f) =
      cochainAction (exteriorHomAction E B c) A a (mixedCochainRestriction i j a c f) := by
  let D₀ := D.comp (LinearMap.id - j.comp L.mkQ) + (j.comp B).comp L.mkQ
  have hi₀ (x : N) : D₀ (i x) = D (i x) := by
    have hx : L.mkQ (i x) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (hL x)
    change D (i x - j (L.mkQ (i x))) + j (B (L.mkQ (i x))) = D (i x)
    rw [hx, map_zero, sub_zero, map_zero, map_zero, add_zero]
  have hj₀ (y : W ⧸ L) : D₀ (j y) = j (B y) := by
    change D (j y - j (L.mkQ (j y))) + j (B (L.mkQ (j y))) = j (B y)
    rw [hj, sub_self, map_zero, zero_add]
  apply mixedCochainRestriction_filtered_cochainAction i j E D D₀ A B L hL
    (fun x ↦ (hi x).trans (hi₀ x).symm) (fun y ↦ (hj₀ y).symm) _ _ a c hf
  · intro x
    rw [LinearMap.sub_apply, hi₀, sub_self]
  · intro y
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (D (j y) - D₀ (j y)) = 0
    rw [map_sub, hj₀, hB, hj, hj, sub_self]

end ClassicalFPP.LieCochain
