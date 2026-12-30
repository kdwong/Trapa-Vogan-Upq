import ClassicalFPP.ParabolicCentralProjection

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "n₊" => positiveRootSubalgebra Q.C.h Q.C.positiveElement
local notation "nₗ" => LieSubalgebra.comap Q.l.incl n₊
local notation "j" => inc Q.l.incl
local notation "i" => inc (LieSubalgebra.inclusion Q.cartan_le_levi)

theorem radical_le_positiveRootSubalgebra : Q.u ≤ n₊ := by
  classical
  let _ := Q.C.rootSystem.indexNeg
  change Q.u.toSubmodule ≤ n₊.toSubmodule
  simp only [u, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun c ↦ iSup_le fun hc ↦ ?_
  by_cases hs : rootSpace Q.C.h (c : Q.C.h → ℂ) = ⊥
  · rw [hs, LieSubmodule.bot_toSubmodule]
    exact bot_le
  have h0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  let w : Weight ℂ Q.C.h 𝔤 := ⟨c, hs⟩
  have hw : w.IsNonZero := fun he ↦ h0 (DFunLike.coe_injective he)
  let α : Q.C.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
  have hα : Q.C.rootBase.IsPos α := by
    by_contra hneg
    have hn := Q.adapted (-α) ((RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase α).mpr hneg)
    have hp : 0 < (Q.C.rootSystem.root α Q.grading).re := hc
    change 0 ≤ (Q.C.rootSystem.root (-α) Q.grading).re at hn
    have he : Q.C.rootSystem.root (-α) = -Q.C.rootSystem.root α :=
      Q.C.rootSystem.root_eq_neg_iff.mpr rfl
    rw [he, LinearMap.neg_apply, Complex.neg_re] at hn
    exact hp.not_ge (neg_nonneg.mp hn)
  exact le_iSup_of_le c (le_iSup_of_le ((Q.C.rootBase_isPos_iff α).mp hα) le_rfl)

/-- The ambient opposite Cartan projection factors through the relative
projection and any Levi projection satisfying the positive-root congruence. -/
theorem leviCartanProjection_comp_centralProjection
    (p : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z : Subalgebra.center ℂ (U Q.l), (z : U Q.l) - i (p z) ∈
      Submodule.span ℂ {v : U Q.l | ∃ (x : nₗ) (w : U Q.l), v = ι (x : Q.l) * w}) :
    p.comp (ParabolicPBW.centralProjection Q) = Q.C.oppositeProjection := by
  let E := existsUnique_opposite_harishChandra_projection_positive
    Q.C.h Q.C.positiveElement Q.C.regular
  refine E.unique (fun z ↦ ?_) E.exists.choose_spec
  let J := Submodule.span ℂ {v : U 𝔤 | ∃ (x : n₊) (w : U 𝔤), v = ι (x : 𝔤) * w}
  have hr : ParabolicPBW.radicalRightIdeal Q ≤ J := by
    apply Submodule.span_mono
    rintro _ ⟨x, w, rfl⟩
    exact ⟨⟨x.val, Q.radical_le_positiveRootSubalgebra x.property⟩, w, rfl⟩
  have hmap : (Submodule.span ℂ {v : U Q.l |
      ∃ (x : nₗ) (w : U Q.l), v = ι (x : Q.l) * w}).map (j).toLinearMap ≤ J := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨x, w, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨((x : Q.l) : 𝔤), x.property⟩, j w, by
      change j (ι (x : Q.l) * w) = ι ((x : Q.l) : 𝔤) * j w
      rw [map_mul, TauCeti.UniversalEnvelopingAlgebra.map_ι]
      rfl⟩
  let ℓ := ParabolicPBW.centralProjection Q z
  have h₁ : (z : U 𝔤) - j ℓ.val ∈ J := hr (ParabolicPBW.central_projection_congruence Q z)
  have h₂ : j (ℓ.val - i (p ℓ)) ∈ J := hmap ⟨_, hp ℓ, rfl⟩
  have hj : (j).comp i = inc Q.C.h.incl :=
    TauCeti.UniversalEnvelopingAlgebra.map_incl_comp_map_inclusion ℂ Q.cartan_le_levi
  change (z : U 𝔤) - (inc Q.C.h.incl) (p ℓ) ∈ J
  rw [← DFunLike.congr_fun hj (p ℓ), AlgHom.comp_apply]
  have he : (z : U 𝔤) - j (i (p ℓ)) = ((z : U 𝔤) - j ℓ.val) + j (ℓ.val - i (p ℓ)) := by
    rw [map_sub]
    abel
  rw [he]
  exact J.add_mem h₁ h₂

end ClassicalFPP.ProperThetaStableParabolic
