import ClassicalFPP.SectionFourParabolicCartanProjectionTransport
import ClassicalFPP.CentralFactorEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacterLieEquiv

/-! The Cartan projection of an actual direct factor of a reductive Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

section Centers
variable (L S : Type*) [LieRing L] [LieAlgebra ℂ L] [LieRing S] [LieAlgebra ℂ S]

/-- The center of the first enveloping factor embeds in that of the product. -/
def productFirstFactorCenter :
    Subalgebra.center ℂ (U L) →ₐ[ℂ] Subalgebra.center ℂ (U (L × S)) :=
  (envelopingCenterMapOfLieEquiv (LieEquiv.prodComm ℂ S L)).comp
    (includeSecondFactorOnCenter (A := S) (S := L))

theorem productFirstFactorCenter_coe (z : Subalgebra.center ℂ (U L)) :
    (productFirstFactorCenter L S z).val = Umap (LieHom.inl ℂ L S) z.val := by
  have he : (LieEquiv.prodComm ℂ S L).toLieHom.comp (LieHom.inr ℂ S L) =
      LieHom.inl ℂ L S := by ext x <;> rfl
  change ((Umap (LieEquiv.prodComm ℂ S L).toLieHom).comp
    (Umap (LieHom.inr ℂ S L))) z.val = _
  rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp, he]

end Centers

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  {L S : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing S] [LieAlgebra ℂ S]
  (e : (L × S) ≃ₗ⁅ℂ⁆ Q.l)

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "f" => e.toLieHom.comp (LieHom.inl ℂ L S)
local notation "pr" => (LieHom.fst ℂ L S).comp e.symm.toLieHom
local notation "J" => Submodule.span ℂ {u : U Q.l |
  ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι ℂ (x : Q.l) * v}

/-- The actual center inclusion obtained from the direct-product Lie equivalence. -/
def parabolicProductFirstCenter : Subalgebra.center ℂ (U L) →ₐ[ℂ]
    Subalgebra.center ℂ (U Q.l) :=
  (envelopingCenterMapOfLieEquiv e).comp (productFirstFactorCenter L S)

theorem parabolicProductFirstCenter_coe (z : Subalgebra.center ℂ (U L)) :
    (parabolicProductFirstCenter Q e z).val = Umap (f) z.val := by
  change Umap e.toLieHom (productFirstFactorCenter L S z).val = _
  rw [productFirstFactorCenter_coe]
  change ((Umap e.toLieHom).comp (Umap (LieHom.inl ℂ L S))) z.val = _
  rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp]

/-- Projecting the original Cartan projection to the first Cartan factor. -/
def parabolicProductFactorCartanProjection (h : LieSubalgebra ℂ L)
    (r : Q.C.h →ₗ⁅ℂ⁆ h)
    (p : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U Q.C.h) :
    Subalgebra.center ℂ (U L) →ₐ[ℂ] U h :=
  (Umap r).comp (p.comp (parabolicProductFirstCenter Q e))

/-- The projected map satisfies the actual factor PBW congruence.
The hypotheses concern only the Cartan square and positive subalgebras. -/
theorem parabolicProductFactorCartanProjection_congruence_of_maps
    {h : Type*} [LieRing h] [LieAlgebra ℂ h]
    (j₀ : h →ₗ⁅ℂ⁆ L) (N : LieSubalgebra ℂ L) (r : Q.C.h →ₗ⁅ℂ⁆ h)
    (hr : j₀.comp r = (pr).comp (j))
    (hN : ∀ x : Q.leviPositiveRootSubalgebra, (pr) (x : Q.l) ∈ N)
    (p : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z, z.val - Umap (j) (p z) ∈ J)
    (z : Subalgebra.center ℂ (U L)) :
    z.val - Umap j₀ (Umap r (p (parabolicProductFirstCenter Q e z))) ∈
      Submodule.span ℂ {u : U L | ∃ (x : N) (v : U L), u = ι ℂ (x : L) * v} := by
  have hleft : (Umap (pr)).comp (Umap (f)) = AlgHom.id ℂ (U L) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, AlgHom.id_apply]
    change ι ℂ (e.symm (e (x, 0))).1 = ι ℂ x
    rw [e.symm_apply_apply]
  have hcenter : Umap (pr) (parabolicProductFirstCenter Q e z).val = z.val := by
    rw [parabolicProductFirstCenter_coe]
    exact DFunLike.congr_fun hleft z.val
  have hcartan : (Umap (pr)).comp (Umap (j)) = (Umap j₀).comp (Umap r) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp, hr]
  have hm := envelopingMap_mem_positive_left_span (pr) Q.leviPositiveRootSubalgebra N hN
    (hp (parabolicProductFirstCenter Q e z))
  rw [map_sub, hcenter, show Umap (pr) (Umap (j) (p (parabolicProductFirstCenter Q e z))) =
    Umap j₀ (Umap r (p (parabolicProductFirstCenter Q e z))) from
      DFunLike.congr_fun hcartan _] at hm
  exact hm

theorem parabolicProductFactorCartanProjection_congruence
    (h N : LieSubalgebra ℂ L) (r : Q.C.h →ₗ⁅ℂ⁆ h)
    (hr : h.incl.comp r = (pr).comp (j))
    (hN : ∀ x : Q.leviPositiveRootSubalgebra, (pr) (x : Q.l) ∈ N)
    (p : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z, z.val - Umap (j) (p z) ∈ J)
    (z : Subalgebra.center ℂ (U L)) :
    z.val - Umap h.incl (parabolicProductFactorCartanProjection Q e h r p z) ∈
      Submodule.span ℂ {u : U L | ∃ (x : N) (v : U L), u = ι ℂ (x : L) * v} :=
  parabolicProductFactorCartanProjection_congruence_of_maps Q e h.incl N r hr hN p hp z

/-- Restriction to the factor center and inclusion of its Cartan
intertwine the original and projected Cartan projections exactly. -/
theorem parabolicProductFactorCartanProjection_natural
    (h N : LieSubalgebra ℂ L) (i : h →ₗ⁅ℂ⁆ Q.C.h) (r : Q.C.h →ₗ⁅ℂ⁆ h)
    (hi : (j).comp i = (f).comp h.incl)
    (hr : h.incl.comp r = (pr).comp (j))
    (hNi : ∀ x : N, (f) (x : L) ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra, (pr) (x : Q.l) ∈ N)
    (p : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z, z.val - Umap (j) (p z) ∈ J) :
    p.comp (parabolicProductFirstCenter Q e) =
      (Umap i).comp (parabolicProductFactorCartanProjection Q e h r p) := by
  exact leviCartanProjection_factor_natural Q h N (f) i hi hNi
    (parabolicProductFirstCenter Q e) (parabolicProductFirstCenter_coe Q e)
    (parabolicProductFactorCartanProjection Q e h r p)
    (parabolicProductFactorCartanProjection_congruence Q e h N r hr hNr p hp) p hp

section LeviCharacter

universe a₁ g₁ w
variable {A₁ B₁ : Type a₁} {g₁ : Type g₁} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation] (Q₁ : ProperThetaStableParabolic P₁ B₁) [Q₁.ambientPair.Presentation]

/-- Let the Levi of `Q₁` be a direct factor of the Levi of `Q`. If
inclusion and projection preserve the positive subalgebras and the
specified Cartan maps, the normalized character restricts to the factor
on every submodule for the action of that factor. -/
theorem leviCharacter_of_productFactor
    (E : (Q₁.l × S) ≃ₗ⁅ℂ⁆ Q.l)
    (i : Q₁.C.h →ₗ⁅ℂ⁆ Q.C.h) (r : Q.C.h →ₗ⁅ℂ⁆ Q₁.C.h)
    (hi : (j).comp i = (E.toLieHom.comp (LieHom.inl ℂ Q₁.l S)).comp
      (LieSubalgebra.inclusion Q₁.cartan_le_levi))
    (hr : (LieSubalgebra.inclusion Q₁.cartan_le_levi).comp r =
      ((LieHom.fst ℂ Q₁.l S).comp E.symm.toLieHom).comp (j))
    (hNi : ∀ x : Q₁.leviPositiveRootSubalgebra,
      E (x.val, 0) ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra,
      (E.symm x.val).1 ∈ Q₁.leviPositiveRootSubalgebra)
    (hρ : ∀ H, Q.rhoL (i H) = Q₁.rhoL H)
    (Z : Representations.{w} Q.leviPair) (ψ : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z ψ)
    (M : Representations.{w} Q₁.leviPair) (T : M.V →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : Q₁.l) (v : M.V), T (M.action x v) = Z.action (E (x, 0)) (T v)) :
    Q₁.HasLeviInfinitesimalCharacter M (ψ.comp i.toLinearMap) := by
  obtain ⟨p, hp, hχ⟩ := hZ
  let j₁ := LieSubalgebra.inclusion Q₁.cartan_le_levi
  let F := parabolicProductFirstCenter Q E
  let q := (Umap r).comp (p.comp F)
  have hq := parabolicProductFactorCartanProjection_congruence_of_maps Q E j₁
    Q₁.leviPositiveRootSubalgebra r hr hNr p hp
  have hn : p.comp F = (Umap i).comp q :=
    leviCartanProjection_natural_of_maps Q j₁ Q₁.leviPositiveRootSubalgebra
      (E.toLieHom.comp (LieHom.inl ℂ Q₁.l S)) i hi hNi F
      (parabolicProductFirstCenter_coe Q E) q hq p hp
  have heval : (cartanEnvelopingEvaluation (ψ + Q.rhoL)).comp (Umap i) =
      cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + Q₁.rhoL) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change cartanEnvelopingEvaluation (ψ + Q.rhoL) (Umap i (ι ℂ x)) =
      cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + Q₁.rhoL) (ι ℂ x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, cartanEnvelopingEvaluation_ι,
      cartanEnvelopingEvaluation_ι]
    change ψ (i x) + Q.rhoL (i x) = ψ (i x) + Q₁.rhoL x
    rw [hρ]
  let firstFactorLieMap := E.toLieHom.comp (LieHom.inl ℂ Q₁.l S)
  have hU (a : U Q₁.l) (v : M.V) :
      T (lift ℂ M.action a v) = lift ℂ Z.action (Umap firstFactorLieMap a) (T v) := by
    have hmap : lift ℂ (Z.action.comp firstFactorLieMap) =
        (lift ℂ Z.action).comp (Umap firstFactorLieMap) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
        TauCeti.UniversalEnvelopingAlgebra.map_ι, lift_ι_apply]
    rw [← AlgHom.comp_apply, ← hmap]
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v
    · rename_i x
      simpa only [lift_ι_apply, firstFactorLieMap, LieHom.comp_apply, LieEquiv.coe_toLieHom,
        LieHom.inl_apply] using hLie x v
    · simp only [Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, map_smul, map_one]
    · rename_i ha hb
      simp only [map_add, LinearMap.add_apply, ha, hb]
    · rename_i ha hb
      simp only [map_mul, Module.End.mul_apply, ha, hb]
  refine ⟨q, hq, ?_⟩
  intro z v
  apply hT
  change T (lift ℂ M.action z.val v) =
    T (((cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + Q₁.rhoL)).comp q) z • v)
  rw [hU, map_smul]
  have hz := hχ (F z) (T v)
  change lift ℂ Z.action (F z).val (T v) =
    (((cartanEnvelopingEvaluation (ψ + Q.rhoL)).comp p).comp F) z • T v at hz
  rw [parabolicProductFirstCenter_coe] at hz
  have hχeq : ((cartanEnvelopingEvaluation (ψ + Q.rhoL)).comp p).comp F =
      (cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + Q₁.rhoL)).comp q := by
    rw [AlgHom.comp_assoc, hn, ← AlgHom.comp_assoc, heval]
  rw [← DFunLike.congr_fun hχeq z]
  exact hz

end LeviCharacter

end ClassicalFPP.SectionFour
