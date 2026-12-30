import ClassicalFPP.DeformationGramIdentity
import ClassicalFPP.DeformationEnvelopingSpan
import ClassicalFPP.DeformationPolynomialInertia
import ClassicalFPP.DeformationLeadingCoefficient
import ClassicalFPP.DeformationNegativeWitness
import ClassicalFPP.HermitianRestriction
import ClassicalFPP.IsotypicProjection
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate InnerProductSpace Polynomial

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem realQuadratic_radical_bot_of_projection {J : Type*}
    [AddCommGroup J] [Module ℂ J] (W : Submodule ℂ J)
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (hs : H.IsSymm) (hl : H.SeparatingLeft)
    (p : J →ₗ[ℂ] W) (hp : ∀ x : W, p x = x)
    (ho : ∀ x y, H (p x) y = H x (p y)) :
    (hermitianRealPart (H.domRestrict₁₂ W W)).toQuadraticMap.radical = ⊥ := by
  have hb (x y : W) : hermitianRealPart (H.domRestrict₁₂ W W) x y =
      hermitianRealPart (H.domRestrict₁₂ W W) y x := by
    change (H (x : J) (y : J)).re = (H (y : J) (x : J)).re
    simpa using congrArg Complex.re (hs.eq (x : J) (y : J))
  rw [QuadraticMap.radical_eq_ker_associated, QuadraticMap.associated_left_inverse _ hb,
    ← LinearMap.separatingLeft_iff_ker_eq_bot]
  intro x hx
  apply Subtype.ext
  apply hl (x : J)
  intro y
  have h : H (x : J) (p y) = 0 := by
    apply Complex.ext
    · exact hx (p y)
    · have h := hx (Complex.I • p y)
      change (H (x : J) (Complex.I • (p y : J))).re = 0 at h
      simpa using h
  simpa only [hp x, h] using ho (x : J) y

local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, by simp⟩ : Ray)

variable {K g₀ U V : Type*} [Group K] [LieRing g₀] [LieAlgebra ℝ g₀]
  [AddCommGroup U] [Module ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {J : Ray → Type*} [∀ t, AddCommGroup (J t)] [∀ t, Module ℂ (J t)]

local notation "𝔤" => (ℂ ⊗[ℝ] g₀)
local notation "𝒰" => UniversalEnvelopingAlgebra ℂ 𝔤

/-- The residual conclusion of Theorem 3.12 in its selected compact realization.
The detecting projections and constant dimension are the hypotheses to be
supplied by the specific normalized parabolic family. -/
theorem exists_negative_on_selected_deformation
    (ρ : Ray → 𝒰 →ₐ[ℂ] Module.End ℂ V)
    (A B : 𝔤 → Module.End ℂ V) (ha : ∀ t X, ρ t (ι ℂ X) = A X + (t.val : ℂ) • B X)
    (κ : ∀ t, Representation ℂ K (J t)) (σ : ∀ t, 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (J t))
    (hIr : ∀ t, IsSimpleModule (jointActionAlgebra (κ t) (σ t)) (J t))
    (a : K → 𝔤 → 𝔤) (hc : ∀ t k X v, κ t k (σ t X v) = σ t (a k X) (κ t k v))
    (S : Ray → Submodule ℂ V) (q : ∀ t, S t →ₗ[ℂ] J t)
    (j : U →ₗ[ℂ] V) (hj : ∀ t u, j u ∈ S t)
    (hS : ∀ t D x, x ∈ S t → ρ t D x ∈ S t)
    (hq : ∀ t D (x : S t), q t ⟨ρ t D x, hS t D x x.property⟩ = lift ℂ (σ t) D (q t x))
    (hj₀ : ∀ t, ∃ u, q t ⟨j u, hj t u⟩ ≠ 0)
    (hjK : ∀ t k u, ∃ v, q t ⟨j v, hj t v⟩ = κ t k (q t ⟨j u, hj t u⟩))
    (W : ∀ t, Submodule ℂ (J t)) [∀ t, FiniteDimensional ℂ (W t)]
    (m : ℕ) (hdim : ∀ t, Module.finrank ℂ (W t) = m)
    (P : Module.End ℂ V) (hP : ∀ t x, x ∈ S t → P x ∈ S t)
    (hid : ∀ x, P (P x) = P x) (hPo : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (p : ∀ t, J t →ₗ[ℂ] W t) (hp : ∀ t (x : W t), p t x = x)
    (hpq : ∀ t (x : S t), (p t (q t x) : J t) = q t ⟨P x, hP t x x.property⟩)
    (H : ∀ t, J t →ₗ⋆[ℂ] J t →ₗ[ℂ] ℂ)
    (hs : ∀ t, (H t).IsSymm) (hl : ∀ t, (H t).SeparatingLeft)
    (ho : ∀ t x y, H t (p t x) y = H t x (p t y))
    (hAdj : ∀ t D x y, H t (lift ℂ (σ t) D x) y =
      H t x (lift ℂ (σ t) (complexEnvelopingAdjoint g₀ D) y))
    (P₀ : V →ₗ[ℂ] U) (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    (hb : ∀ u x, b u (P₀ x) = ⟪j u, x⟫_ℂ)
    (hbase : ∀ t u (x : S t), H t (q t ⟨j u, hj t u⟩) (q t x) = b u (P₀ x))
    (Y : g₀) (u : U)
    (hB : ∀ x y, ⟪B ((1 : ℂ) ⊗ₜ[ℝ] Y) x, y⟫_ℂ = ⟪x, B ((1 : ℂ) ⊗ₜ[ℝ] Y) y⟫_ℂ)
    (hne : P (B ((1 : ℂ) ⊗ₜ[ℝ] Y) (j u)) ≠ 0) :
    ∃ v : W zeroRay, (H zeroRay v v).re < 0 := by
  let Q (t : Ray) := (hermitianRealPart ((H t).domRestrict₁₂ (W t) (W t))).toQuadraticMap
  let w (t : Ray) (d : 𝒰 × U) := p t (q t ⟨ρ t d.1 (j d.2), hS t _ _ (hj t d.2)⟩)
  have hw (t : Ray) (d : 𝒰 × U) : (w t d : J t) =
      q t ⟨P (ρ t d.1 (j d.2)), hP t _ (hS t _ _ (hj t d.2))⟩ := hpq t _
  have hspan (t : Ray) : Submodule.span ℝ (Set.range (w t)) = ⊤ := by
    let j' := (q t).comp (j.codRestrict (S t) (hj t))
    have he : w t = (fun d : 𝒰 × U ↦ p t (lift ℂ (σ t) d.1 (j' d.2))) := by
      funext d
      exact congrArg (p t) (hq t d.1 ⟨j d.2, hj t d.2⟩)
    rw [he]
    let := hIr t
    exact projected_enveloping_seed_span_eq_top (κ t) (σ t) a (hc t) j' (hj₀ t)
      (hjK t) (p t) (fun x ↦ ⟨x, hp t x⟩)
  have horth (t : Ray) (x y : S t) :
      H t (q t ⟨P x, hP t x x.property⟩) (q t y) =
      H t (q t x) (q t ⟨P y, hP t y y.property⟩) := by
    rw [← hpq t x, ← hpq t y]
    exact ho t _ _
  have hinv (t : Ray) (D : 𝒰) (x y : S t) :
      H t (q t ⟨ρ t D x, hS t D x x.property⟩) (q t y) =
        H t (q t x) (q t ⟨ρ t (complexEnvelopingAdjoint g₀ D) y, hS t _ y y.property⟩) := by
    rw [hq, hq]
    exact hAdj t _ _ _
  have hGram (i k : 𝒰 × U) := deformation_projected_gram_polynomial Subtype.val ρ A B ha
    S q H j P P₀ b hj hS hP hid horth hinv hbase i.1 k.1 i.2 k.2
  have hcoeff (i k : 𝒰 × U) : ∃ f : ℂ[X], ∀ t,
      QuadraticMap.associatedHom ℝ (Q t) (w t i) (w t k) = (f.eval (t.val : ℂ)).re := by
    obtain ⟨f, hf⟩ := hGram i k
    refine ⟨f, fun t ↦ ?_⟩
    have hsymm (x y : W t) : hermitianRealPart ((H t).domRestrict₁₂ (W t) (W t)) x y =
        hermitianRealPart ((H t).domRestrict₁₂ (W t) (W t)) y x := by
      change (H t (x : J t) (y : J t)).re = (H t (y : J t) (x : J t)).re
      simpa using congrArg Complex.re ((hs t).eq (x : J t) (y : J t))
    dsimp only [Q]
    rw [QuadraticMap.associated_left_inverse ℝ hsymm]
    change (H t (w t i) (w t k)).re = _
    rw [hw, hw]
    exact congrArg Complex.re (hf t).2
  have hd (t : Ray) : Module.finrank ℝ (W t) = 2 * m := by
    rw [finrank_real_of_complex, hdim]
  have hn (t : Ray) : (Q t).radical = ⊥ :=
    realQuadratic_radical_bot_of_projection (W t) (H t) (hs t) (hl t) (p t) (hp t) (ho t)
  let : PreconnectedSpace Ray := Subtype.preconnectedSpace isPreconnected_Ici
  have hi (t : Ray) : sigNeg (Q t) = sigNeg (Q zeroRay) :=
    (deformation_inertia_eq_of_spanning_polynomial_gram Q (2 * m) hd hn
      Subtype.val continuous_subtype_val w hspan hcoeff t zeroRay).2
  let X : 𝔤 := (1 : ℂ) ⊗ₜ[ℝ] Y
  let D : 𝒰 := ι ℂ X
  have hadj : complexEnvelopingAdjoint g₀ D = -D := by
    simp only [D, X, complexEnvelopingAdjoint_ι, complexificationConjugation_tmul, map_one]
  obtain ⟨f, hfdeg, hfl, hf⟩ := deformation_diagonal_polynomial (A X) (B X) P (j u) hB hPo hid hne
  obtain ⟨_, hdiag⟩ := hGram (D, u) (D, u)
  have hev (t : Ray) : Q t (w t (D, u)) = f.eval (t : ℝ) := by
    change (H t (w t (D, u)) (w t (D, u))).re = _
    simp only [hw]
    rw [(hdiag t).1, hb, hadj, map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re,
      hf, show ρ t D = A X + (t.val : ℂ) • B X from ha t X]
  have hfl' : f.leadingCoeff < 0 := by
    rw [hfl]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
  exact exists_negative_at_zero_of_polynomial_diagonal Q (fun t ↦ w t (D, u)) f
    (by rw [hfdeg]; decide) hfl' hev hi


/-- The residual negativity conclusion with the projections obtained from the
fixed compact representation and the form normalized on the full lowest type. -/
theorem exists_negative_on_selected_compact_family
    {F L : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (τ : Representation ℂ K F) (μ : Representation ℂ K L) (kV : Representation ℂ K V)
    [IsIrreducible τ] [IsIrreducible μ] [IsSemisimpleRepresentation kV]
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ v, v ≠ 0 → 0 < (bτ v v).re)
    (hiτ : ∀ k x y, bτ (τ k x) (τ k y) = bτ x y)
    (bμ : L →ₗ⋆[ℂ] L →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ v, v ≠ 0 → 0 < (bμ v v).re)
    (hiμ : ∀ k x y, bμ (μ k x) (μ k y) = bμ x y)
    (hkV : ∀ k x y, ⟪kV k x, kV k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (ρ : Ray → 𝒰 →ₐ[ℂ] Module.End ℂ V)
    (A B : 𝔤 → Module.End ℂ V) (ha : ∀ t X, ρ t (ι ℂ X) = A X + (t.val : ℂ) • B X)
    (κ : ∀ t, Representation ℂ K (J t)) [∀ t, IsSemisimpleRepresentation (κ t)]
    (σ : ∀ t, 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (J t))
    (hIr : ∀ t, IsSimpleModule (jointActionAlgebra (κ t) (σ t)) (J t))
    (a : K → 𝔤 → 𝔤) (hc : ∀ t k X v, κ t k (σ t X v) = σ t (a k X) (κ t k v))
    (S : Ray → Subrepresentation kV) (q : ∀ t, (S t).toRepresentation.IntertwiningMap (κ t))
    (hj : ∀ t (v : isotypic μ kV), v.val ∈ (S t).toSubmodule)
    (hS : ∀ t D x, x ∈ (S t).toSubmodule → ρ t D x ∈ (S t).toSubmodule)
    (hq : ∀ t D (x : (S t).toSubmodule),
      q t ⟨ρ t D x, hS t D x x.property⟩ = lift ℂ (σ t) D (q t x))
    (hU : ∃ v : isotypic μ kV, v ≠ 0)
    [∀ t, FiniteDimensional ℂ (isotypic τ (κ t))]
    (m : ℕ) (hdim : ∀ t, Module.finrank ℂ (isotypic τ (κ t)) = m)
    (H : ∀ t, J t →ₗ⋆[ℂ] J t →ₗ[ℂ] ℂ)
    (hs : ∀ t, (H t).IsSymm) (hl : ∀ t, (H t).SeparatingLeft)
    (hH : ∀ t k x y, H t (κ t k x) (κ t k y) = H t x y)
    (hAdj : ∀ t D x y, H t (lift ℂ (σ t) D x) y =
      H t x (lift ℂ (σ t) (complexEnvelopingAdjoint g₀ D) y))
    (hnorm : ∀ t (v w : isotypic μ kV),
      H t (q t ⟨v, hj t v⟩) (q t ⟨w, hj t w⟩) = ⟪v.val, w.val⟫_ℂ)
    (Y : g₀) (u : isotypic μ kV) (w : isotypic τ kV)
    (hB : ∀ x y, ⟪B ((1 : ℂ) ⊗ₜ[ℝ] Y) x, y⟫_ℂ = ⟪x, B ((1 : ℂ) ⊗ₜ[ℝ] Y) y⟫_ℂ)
    (hne : ⟪w.val, B ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val⟫_ℂ ≠ 0) :
    ∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0 := by
  obtain ⟨P, hid, hPo, _, hfix, hP, p, hp, ho, hpq⟩ :=
    exists_compatible_hermitian_isotypic_projections τ kV bτ hsτ hpτ hiτ hkV S κ q H hs hl hH
  obtain ⟨R, _, hRo, hR, hRfix, _, r, _, hro, hrq⟩ :=
    exists_compatible_hermitian_isotypic_projections μ kV bμ hsμ hpμ hiμ hkV S κ q H hs hl hH
  let P₀ := R.codRestrict (isotypic μ kV) hR
  let b := (innerₛₗ (𝕜 := ℂ) (E := V)).domRestrict₁₂ (isotypic μ kV) (isotypic μ kV)
  have hb (v : isotypic μ kV) (x : V) : b v (P₀ x) = ⟪v.val, x⟫_ℂ :=
    (hRo v x).symm.trans (by rw [hRfix v])
  have hbase (t : Ray) (v : isotypic μ kV) (x : (S t).toSubmodule) :
      H t (q t ⟨v, hj t v⟩) (q t x) = b v (P₀ x) := by
    have hv : (r t (q t ⟨v, hj t v⟩) : J t) = q t ⟨v, hj t v⟩ := by
      rw [hrq]
      exact congrArg (fun z : (S t).toSubmodule ↦ q t z) (Subtype.ext (hRfix v))
    calc
      _ = H t (r t (q t ⟨v, hj t v⟩)) (q t x) :=
        congrArg (fun z : J t ↦ H t z (q t x)) hv.symm
      _ = H t (q t ⟨v, hj t v⟩) (r t (q t x)) := hro t _ _
      _ = b v (P₀ x) := (congrArg (H t (q t ⟨v, hj t v⟩)) (hrq t x)).trans (hnorm t v (P₀ x))
  have hj₀ (t : Ray) : ∃ v : isotypic μ kV, q t ⟨v, hj t v⟩ ≠ 0 := by
    obtain ⟨v, hv⟩ := hU
    refine ⟨v, fun hz ↦ hv (Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp ?_))⟩
    simpa only [hz, map_zero, LinearMap.zero_apply] using (hnorm t v v).symm
  have hjK (t : Ray) (k : K) (v : isotypic μ kV) :
      ∃ z : isotypic μ kV, q t ⟨z, hj t z⟩ = κ t k (q t ⟨v, hj t v⟩) :=
    ⟨(isotypicSubrepresentation μ kV).toRepresentation k v, (q t).isIntertwining _ _ k ⟨v, hj t v⟩⟩
  have hd : P (B ((1 : ℂ) ⊗ₜ[ℝ] Y) u) ≠ 0 := by
    intro he
    apply hne
    simpa only [hfix w, he, inner_zero_right] using hPo w (B ((1 : ℂ) ⊗ₜ[ℝ] Y) u)
  exact exists_negative_on_selected_deformation ρ A B ha κ σ hIr a hc
    (fun t ↦ (S t).toSubmodule) (fun t ↦ (q t).toLinearMap) (isotypic μ kV).subtype
    hj hS hq hj₀ hjK (fun t ↦ isotypic τ (κ t)) m hdim P hP hid hPo p hp hpq H hs hl ho
    hAdj P₀ b hb hbase Y u hB hd
end ClassicalFPP
