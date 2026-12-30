import ClassicalFPP.AdjointTrace
import ClassicalFPP.ParabolicHermitian

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "c₀" => complexificationConjugation g₀
local notation "κ" => killingForm ℂ 𝔤

private theorem killingForm_gradingEigenspace {α β : ℂ} {x y : 𝔤}
    (hx : x ∈ Q.gradingAction.eigenspace α) (hy : y ∈ Q.gradingAction.eigenspace β)
    (hn : α + β ≠ 0) : κ x y = 0 := by
  have ex : ⁅(Q.grading : 𝔤), x⁆ = α • x := Module.End.mem_eigenspace_iff.mp hx
  have ey : ⁅(Q.grading : 𝔤), y⁆ = β • y := Module.End.mem_eigenspace_iff.mp hy
  have e : κ ⁅(Q.grading : 𝔤), x⁆ y = -κ x ⁅(Q.grading : 𝔤), y⁆ :=
    LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 Q.grading x y
  rw [ex, ey, map_smul, LinearMap.smul_apply, map_smul] at e
  have h : (α + β) * κ x y = 0 := by
    rw [add_mul, ← smul_eq_mul α, ← smul_eq_mul β, e, neg_add_cancel]
  exact (mul_eq_zero.mp h).resolve_left hn

theorem gradingPart_mono {S T : Set ℂ} (h : S ⊆ T) : Q.gradingPart S ≤ Q.gradingPart T :=
  iSup_le fun z ↦ iSup_le fun hz ↦ le_iSup_of_le z (le_iSup_of_le (h hz) le_rfl)

private theorem killingForm_gradingPart {S T : Set ℂ}
    (h : ∀ α ∈ S, ∀ β ∈ T, α + β ≠ 0) {x y : 𝔤}
    (hx : x ∈ Q.gradingPart S) (hy : y ∈ Q.gradingPart T) : κ x y = 0 := by
  apply (LinearMap.mem_ker (f := (κ).flip y)).mp
  refine (show Q.gradingPart S ≤ LinearMap.ker ((κ).flip y) from
    iSup_le fun α ↦ iSup_le fun hα z hz ↦ ?_) hx
  apply (LinearMap.mem_ker (f := (κ).flip y)).mpr
  change κ z y = 0
  apply (LinearMap.mem_ker (f := κ z)).mp
  refine (show Q.gradingPart T ≤ LinearMap.ker (κ z) from
    iSup_le fun β ↦ iSup_le fun hβ w hw ↦ ?_) hy
  exact (LinearMap.mem_ker (f := κ z)).mpr (Q.killingForm_gradingEigenspace hz hw (h α hα β hβ))

private theorem killingForm_opposite {x y : 𝔤} (hx : x ∈ Q.oppositeRadical)
    (hy : y ∈ Q.oppositeParabolic) : κ x y = 0 := by
  have hle : Q.oppositeParabolic.toSubmodule ≤ Q.gradingPart {z | z.re ≤ 0} := by
    change Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule ≤ _
    rw [Q.levi_eq_gradingPart, Q.oppositeRadical_eq_gradingPart]
    exact sup_le (Q.gradingPart_mono fun z hz ↦ le_of_eq (show z.re = 0 from hz))
      (Q.gradingPart_mono fun z hz ↦ le_of_lt (show z.re < 0 from hz))
  have hx' : x ∈ Q.gradingPart {z | z.re < 0} := Q.oppositeRadical_eq_gradingPart ▸ hx
  refine Q.killingForm_gradingPart (S := {z | z.re < 0}) (T := {z | z.re ≤ 0}) ?_ hx' (hle hy)
  intro α hα β hβ he
  have hzero : α.re + β.re = 0 := by
    simpa only [Complex.add_re, Complex.zero_re] using congrArg Complex.re he
  linarith [show α.re < 0 from hα, show β.re ≤ 0 from hβ]

/-- The opposite nilradical is Killing-orthogonal to the opposite parabolic. -/
theorem killingForm_opposite_oppositeParabolic {x y : 𝔤} (hx : x ∈ Q.oppositeRadical)
    (hy : y ∈ Q.oppositeParabolic) : κ x y = 0 :=
  Q.killingForm_opposite hx hy

/-- The pairing of the nilradical with its complex conjugate via the Killing form. -/
def radicalKillingPairing : Q.u →ₗ⋆[ℂ] Q.u →ₗ[ℂ] ℂ :=
  let c : Q.u →ₛₗ[starRingEnd ℂ] 𝔤 :=
    { toFun := fun x ↦ c₀ (x : 𝔤)
      map_add' := fun x y ↦ map_add c₀ (x : 𝔤) (y : 𝔤)
      map_smul' := fun r x ↦ complexificationConjugation_smul g₀ r (x : 𝔤) }
  (LinearMap.comp κ c).compl₂ Q.u.incl.toLinearMap

theorem radicalKillingPairing_separating : Q.radicalKillingPairing.SeparatingLeft := by
  intro x hx
  have hzero : c₀ (x : 𝔤) = 0 := by
    apply (IsKilling.killingForm_nondegenerate ℂ 𝔤).1
    intro y
    have hy : c₀ y ∈ Q.q.toSubmodule ⊔ Q.oppositeRadical.toSubmodule := by
      rw [Q.isCompl_parabolic_oppositeRadical.sup_eq_top]
      trivial
    obtain ⟨A, hA, N, hN, e⟩ := Submodule.mem_sup.mp hy
    have ey : y = c₀ A + c₀ N := by
      simpa only [map_add, complexificationConjugation_involutive] using (congrArg c₀ e).symm
    have hn : κ (c₀ (x : 𝔤)) (c₀ N) = 0 := hx ⟨c₀ N, Q.conjugation_mem_radical hN⟩
    rw [ey, map_add, Q.killingForm_opposite (Q.conjugation_mem_oppositeRadical x.property)
      (Q.conjugation_mem_oppositeParabolic hA), hn, zero_add]
  apply Subtype.ext
  change (x : 𝔤) = 0
  simpa only [complexificationConjugation_involutive, map_zero] using congrArg c₀ hzero

private abbrev leviRadicalAction (X : Q.l) : Module.End ℂ Q.u :=
  Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic X)

/-- The nilradical trace is purely imaginary on the real Levi. -/
theorem trace_radicalAction_levi_conjugation (X : Q.l) :
    LinearMap.trace ℂ Q.u (Q.leviRadicalAction (Q.leviConjugation X)) =
      -conj (LinearMap.trace ℂ Q.u (Q.leviRadicalAction X)) := by
  have h (v w : Q.u) :
      Q.radicalKillingPairing (Q.leviRadicalAction X v) w =
        Q.radicalKillingPairing v ((-Q.leviRadicalAction (Q.leviConjugation X)) w) := by
    change κ (c₀ ((Q.leviRadicalAction X v : Q.u) : 𝔤)) (w : 𝔤) =
      κ (c₀ (v : 𝔤)) (-((Q.leviRadicalAction (Q.leviConjugation X) w : Q.u) : 𝔤))
    have h₁ : ((Q.leviRadicalAction X v : Q.u) : 𝔤) = ⁅(X : 𝔤), (v : 𝔤)⁆ :=
      Q.radical_lie _ _
    have h₂ : ((Q.leviRadicalAction (Q.leviConjugation X) w : Q.u) : 𝔤) =
        ⁅c₀ (X : 𝔤), (w : 𝔤)⁆ := Q.radical_lie _ _
    rw [h₁, h₂, LieHom.map_lie, map_neg]
    exact LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 (c₀ (X : 𝔤)) (c₀ (v : 𝔤)) w
  have e := trace_eq_conj_of_adjoint Q.radicalKillingPairing Q.radicalKillingPairing_separating
    (Q.leviRadicalAction X) (-Q.leviRadicalAction (Q.leviConjugation X)) h
  rw [map_neg] at e
  simpa only [neg_neg] using congrArg (fun z : ℂ ↦ -z) e

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The determinant twist preserves adjointness of the Levi form. -/
theorem leviDeterminantTwist_adjoint (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (h : ∀ (X : Q.l) v w, b (σ X v) w = b v (-σ (Q.leviConjugation X) w))
    (X : Q.l) (v w : V) :
    b (Q.leviDeterminantTwist σ X v) w =
      b v (-Q.leviDeterminantTwist σ (Q.leviConjugation X) w) := by
  let τ (Y : Q.l) := LinearMap.trace ℂ Q.u (Q.leviRadicalAction Y)
  have hτ : τ (Q.leviConjugation X) = -conj (τ X) := Q.trace_radicalAction_levi_conjugation X
  have hx (Y : Q.l) (z : V) : Q.leviDeterminantTwist σ Y z = σ Y z + τ Y • z :=
    Q.leviDeterminantTwist_apply σ Y z
  simp only [hx, map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
    neg_add, map_neg, hτ, neg_smul, neg_neg]
  exact congrArg (fun z : ℂ ↦ z + conj (τ X) • b v w) (by simpa only [LinearMap.neg_apply, map_neg] using h X v w)

open UniversalEnvelopingAlgebra in
/-- The invariant form on opposite enveloping induction of the
determinant-twisted Levi representation. -/
theorem exists_normalizedOppositeEnvelopingHermitian (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : b.IsSymm)
    (h : ∀ (X : Q.l) v w, b (σ X v) w = b v (-σ (Q.leviConjugation X) w)) :
    let τ := Q.leviDeterminantTwist σ
    let d := τ.comp Q.oppositeLeviProjection
    let I := compactLieInducedModule Q.oppositeParabolic d
    let j := compactLieInducedGenerator Q.oppositeParabolic d
    ∃ H : I →ₗ⋆[ℂ] I →ₗ[ℂ] ℂ, H.IsSymm ∧
      (∀ (v w : V) (u : UniversalEnvelopingAlgebra ℂ 𝔤),
        H (j v) (u • j w) = b v (lift ℂ τ (Q.envelopingProjection u) w)) ∧
      (∀ (u : UniversalEnvelopingAlgebra ℂ 𝔤) x y,
        H (u • x) y = H x (complexEnvelopingAdjoint g₀ u • y)) :=
  Q.exists_oppositeEnvelopingHermitian (Q.leviDeterminantTwist σ) b hs
    (Q.leviDeterminantTwist_adjoint σ b h)

end ClassicalFPP.ProperThetaStableParabolic
