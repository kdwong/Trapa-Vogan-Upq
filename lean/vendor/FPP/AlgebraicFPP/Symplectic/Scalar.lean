import AlgebraicFPP.HCForms
import ClassicalFPP.RationalCompactForms
import ClassicalFPP.CompactTypeExistence
import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.HermitianComparison
import ClassicalFPP.IsotypicSums

/-! A nonzero invariant form on a simple Harish–Chandra object is
nondegenerate and unique up to a nonzero real multiple. -/

noncomputable section
open WithConv Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace ClassicalFPP.ABPTV.InvariantHermitianForm
open RationalComodule

universe u
variable {A₀ g₀ : Type u} {K : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀] [Group K]
  {P : CartanPair A₀ g₀} {ρ : P.pairCoordinates.Presentation} {X : HC.{u} ρ.pair}
  (H : InvariantHermitianForm (P := P) ρ X)
  (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
  (κ : K → A₀ →ₐ[ℝ] ℝ) (hκ : ∀ k, (ε k).ofConv = complexPoint A₀ (κ k))

local notation "M" => inCoordinates (P := P.pairCoordinates) ρ X

include hκ in
theorem form_invariant (k : K) (v w : X.obj.V) :
    H.toForm (atPoint (ε k).ofConv (M).coaction v)
      (atPoint (ε k).ofConv (M).coaction w) = H.toForm v w := by
  simpa only [hκ, ABPTV.actAtRealPoint, atPoint, TauCeti.Comodule.coactComponent] using
    H.property.2.1 (κ k) v w

include hε in
/-- Every nonzero invariant sesquilinear form on an irreducible Harish–Chandra module
has zero left radical. -/
theorem invariant_separatingLeft_of_irreducible (b : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hK : ∀ k v w, b (atPoint (ε k).ofConv (M).coaction v)
      (atPoint (ε k).ofConv (M).coaction w) = b v w)
    (hLie : ∀ (Y : g₀) v w, b (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v) w +
      b v (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) w) = 0)
    (hX : (M).IsIrreducible) (hne : b ≠ 0) : b.SeparatingLeft := by
  let := (M).coaction
  let R := LinearMap.ker b
  let ρ := (pointRepresentation (M).coaction).comp ε
  have hR (k : K) (v : X.obj.V) (hv : v ∈ R) : atPoint (ε k).ofConv (M).coaction v ∈ R := by
    apply LinearMap.ext
    intro w
    have h := hK k v (ρ k⁻¹ w)
    change b (ρ k v) (ρ k (ρ k⁻¹ w)) = b v (ρ k⁻¹ w) at h
    rw [Representation.self_inv_apply] at h
    exact h.trans (DFunLike.congr_fun hv _)
  let S := subcomoduleOfSeparatingPoints (fun k ↦ (ε k).ofConv) hε (M).coaction R hR
  have hreal (Y : g₀) (v : X.obj.V) (hv : v ∈ R) : X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v ∈ R := by
    apply LinearMap.ext
    intro w
    have h := hLie Y v w
    rw [DFunLike.congr_fun hv _, LinearMap.zero_apply, add_zero] at h
    simpa only [LinearMap.zero_apply] using h
  have hstable (Z : ℂ ⊗[ℝ] g₀) (v : X.obj.V) (hv : v ∈ S) : X.obj.lieAction Z v ∈ S := by
    change v ∈ R at hv
    change X.obj.lieAction Z v ∈ R
    induction Z using TensorProduct.induction_on with
    | zero => simpa only [map_zero, LinearMap.zero_apply] using R.zero_mem
    | add Z T hZ hT => simpa only [map_add, LinearMap.add_apply] using R.add_mem hZ hT
    | tmul a Y =>
      rw [show a ⊗ₜ[ℝ] Y = a • ((1 : ℂ) ⊗ₜ[ℝ] Y) by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply]
      exact R.smul_mem a (hreal Y v hv)
  rcases hX.2 S hstable with hs | hs
  · intro v hv
    have hvS : v ∈ S := LinearMap.ext hv
    simpa only [hs, TauCeti.Subcomodule.mem_bot] using hvS
  · apply False.elim
    apply hne
    apply LinearMap.ext
    intro v
    have hv : v ∈ S := hs ▸ TauCeti.Subcomodule.mem_top v
    exact hv

include hε hκ in
/-- Every nonzero invariant Hermitian form on an irreducible Harish–Chandra module
is nondegenerate. -/
theorem nondegenerate_of_irreducible (hX : (M).IsIrreducible) (hne : H.toForm ≠ 0) :
    H.Nondegenerate := by
  have hl := invariant_separatingLeft_of_irreducible (P := P) (ρ := ρ) (X := X) ε hε H.toForm
    (form_invariant H ε κ hκ) H.property.2.2 hX hne
  exact ⟨hl, fun v hv ↦ hl v fun w ↦ H.property.1.eq_iff.mpr (hv w)⟩

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

include hε hκ in
/-- Full rational compact types have nondegenerate restrictions of a nondegenerate
invariant Harish–Chandra form. -/
theorem isotypic_nondegenerate (hc : ∀ a : ℂ ⊗[ℝ] A₀,
    Continuous fun k ↦ (ε k).ofConv a) (hH : H.Nondegenerate) (τ : CompactType A₀) :
    (H.toForm.domRestrict₁₂ (τ.isotypic (M).coaction)
      (τ.isotypic (M).coaction)).Nondegenerate :=
  τ.isotypic_nondegenerate_of_compactPoints (M).coaction ε hε hc H.toForm hH H.property.1
    (form_invariant H ε κ hκ)

include hε hκ in
/-- Two nonzero invariant Hermitian forms on an irreducible admissible module
differ by a nonzero real scalar. -/
theorem exists_nonzero_real_scalar (G : InvariantHermitianForm (P := P) ρ X)
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hX : (M).IsIrreducible) (hH : H.toForm ≠ 0) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  let := hX.1
  let := (M).coaction
  obtain ⟨τ, hτ⟩ := exists_occurring_compactType (M).coaction
  let := τ.action
  let S := τ.isotypic (M).coaction
  have hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀) :=
    fun a b h ↦ hε a b fun k ↦ h (ε k).ofConv
  let : Module.Finite ℂ S := τ.isotypic_finite (M).coaction hB (admissible (P := P) ρ X)
  let : Nontrivial S := τ.isotypic_nontrivial_of_occurs (M).coaction hτ
  let δ := (pointRepresentation τ.action).comp ε
  let ξ := (pointRepresentation (M).coaction).comp ε
  let : Representation.IsIrreducible δ := restriction_irreducible ε hε τ.action τ.simple
  let : Representation.IsSemisimpleRepresentation ξ := restriction_semisimple ε hε
    (CompactHecke.isLinearlyReductive_of_compactPoints ε hc hε) (M).coaction
  have he : ClassicalFPP.isotypic δ ξ = S :=
    (restriction_isotypic ε hε τ.action (M).coaction).trans
      (τ.evaluation_range (M).coaction)
  obtain ⟨p, hp, hpinv, hpos⟩ := exists_positive_invariant_form_of_compactPoints ε hc τ.action
  obtain ⟨C, hC⟩ := exists_isCompl (isotypicSubrepresentation δ ξ)
  have htop : ClassicalFPP.isotypic δ ξ ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have horth (J : InvariantHermitianForm (P := P) ρ X) (c : C.toSubmodule) (x : S) :
      J.toForm x.val c.val = 0 :=
    J.property.1.eq_iff.mpr (disjoint_isotypic_pairing_zero δ ξ p hp hpos hpinv J.toForm
      (form_invariant J ε κ hκ) C hC.disjoint.symm c x.val (he.symm ▸ x.property))
  obtain ⟨a, v, hv, hker⟩ := exists_sesquilinear_scalar_kernel
    (H.toForm.domRestrict₁₂ S S) (G.toForm.domRestrict₁₂ S S)
    (isotypic_nondegenerate H ε hε κ hκ hc
      (nondegenerate_of_irreducible H ε hε κ hκ hX hH) τ)
  let b := G.toForm - a • H.toForm
  have hrad (w : X.obj.V) : b v.val w = 0 := by
    have hw : w ∈ ClassicalFPP.isotypic δ ξ ⊔ C.toSubmodule := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨i, hi, c, hc, rfl⟩ := Submodule.mem_sup.mp hw
    change G.toForm v.val (i + c) - a * H.toForm v.val (i + c) = 0
    rw [map_add, map_add, horth G ⟨c, hc⟩ v, horth H ⟨c, hc⟩ v, add_zero, add_zero]
    exact sub_eq_zero.mpr (hker ⟨i, he ▸ hi⟩)
  have hzero : b = 0 := by
    by_contra hb
    apply hv
    apply Subtype.ext
    apply invariant_separatingLeft_of_irreducible (P := P) (ρ := ρ) (X := X) ε hε b ?_ ?_ hX hb v.val hrad
    · intro k u w
      change G.toForm (atPoint (ε k).ofConv (M).coaction u)
          (atPoint (ε k).ofConv (M).coaction w) -
        a * H.toForm (atPoint (ε k).ofConv (M).coaction u)
          (atPoint (ε k).ofConv (M).coaction w) =
        G.toForm u w - a * H.toForm u w
      rw [form_invariant G ε κ hκ, form_invariant H ε κ hκ]
    · intro Y u w
      change (G.toForm (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) u) w -
          a * H.toForm (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) u) w) +
        (G.toForm u (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) w) -
          a * H.toForm u (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) w)) = 0
      rw [sub_add_sub_comm, ← mul_add, G.property.2.2, H.property.2.2, mul_zero, sub_self]
  have hcomplex : G.toForm = a • H.toForm := sub_eq_zero.mp hzero
  obtain ⟨r, hr⟩ := scalar_real_of_hermitian H.toForm G.toForm H.property.1 G.property.1 hH hcomplex
  refine ⟨r, ?_, hr ▸ hcomplex⟩
  intro hr0
  apply hG
  simp only [hr, hr0, Complex.ofReal_zero, zero_smul] at hcomplex
  exact hcomplex

include hε hκ in
/-- Uniqueness of the invariant form on a simple object of the Serre subcategory. -/
theorem scalar_of_simple (G : InvariantHermitianForm (P := P) ρ X)
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hs : CategoryTheory.Simple X) (hH : H.Nondegenerate) (hG : G.Nondegenerate) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  have hi := (inCoordinates_simple (P := P.pairCoordinates) ρ X).mp hs
  let _ : Nontrivial X.obj.V := hi.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
  exact H.exists_nonzero_real_scalar ε hε κ hκ G hc hi
    (fun he ↦ hv (hH.1 v (by simp [he]))) (fun he ↦ hv (hG.1 v (by simp [he])))

end ClassicalFPP.ABPTV.InvariantHermitianForm
