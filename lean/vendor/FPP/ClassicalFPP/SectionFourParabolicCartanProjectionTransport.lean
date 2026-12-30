import ClassicalFPP.CartanPBWRetraction
import ClassicalFPP.CentralShiftPolynomial
import ClassicalFPP.ParabolicLeviPositiveProjection

/-! Naturality of the actual reductive Levi Cartan projection. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- A Lie homomorphism carrying one positive subalgebra into another
carries the corresponding positive-left PBW spans into one another. -/
theorem envelopingMap_mem_positive_left_span
    {L G : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing G] [LieAlgebra ℂ G]
    (f : L →ₗ⁅ℂ⁆ G) (N : LieSubalgebra ℂ L) (N' : LieSubalgebra ℂ G)
    (hN : ∀ x : N, f (x : L) ∈ N') {u : UniversalEnvelopingAlgebra ℂ L}
    (hu : u ∈ Submodule.span ℂ {a | ∃ (x : N) (v : UniversalEnvelopingAlgebra ℂ L),
      a = ι ℂ (x : L) * v}) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ f u ∈
      Submodule.span ℂ {a | ∃ (x : N') (v : UniversalEnvelopingAlgebra ℂ G),
        a = ι ℂ (x : G) * v} := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, v, rfl⟩
    rw [map_mul, TauCeti.UniversalEnvelopingAlgebra.map_ι]
    exact Submodule.subset_span ⟨⟨f x, hN x⟩, _, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

universe a g w
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "J" => Submodule.span ℂ {u : U Q.l |
  ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι ℂ (x : Q.l) * v}

/-- A Levi Cartan representative modulo positive-left terms is unique.
Only the ambient semisimple algebra is used for the PBW retraction. -/
theorem leviCartanRepresentative_unique (w : U Q.l) (a b : U Q.C.h)
    (ha : w - Umap j a ∈ J) (hb : w - Umap j b ∈ J) : a = b := by
  let F := Umap Q.l.incl
  let N := positiveRootSubalgebra Q.C.h Q.C.positiveElement
  let JG := Submodule.span ℂ {u : U (ℂ ⊗[ℝ] g₀) |
    ∃ (x : N) (v : U (ℂ ⊗[ℝ] g₀)), u = ι ℂ (x : ℂ ⊗[ℝ] g₀) * v}
  have hk : JG ≤ Q.C.cartanPBWRetraction.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, v, rfl⟩
    exact LinearMap.mem_ker.mpr (Q.C.cartanPBWRetraction_positive_mul x v)
  have hcomp : F.comp (Umap j) = Umap Q.C.h.incl :=
    TauCeti.UniversalEnvelopingAlgebra.map_incl_comp_map_inclusion ℂ Q.cartan_le_levi
  have hvalue (v : U Q.C.h) (hv : w - Umap j v ∈ J) :
      Q.C.cartanPBWRetraction (F w) = v := by
    have hm := envelopingMap_mem_positive_left_span Q.l.incl
      Q.leviPositiveRootSubalgebra N (fun x ↦ x.property) hv
    change F (w - Umap j v) ∈ JG at hm
    rw [map_sub, show F (Umap j v) = Umap Q.C.h.incl v from
      DFunLike.congr_fun hcomp v] at hm
    have hz := LinearMap.mem_ker.mp (hk hm)
    rwa [map_sub, Q.C.cartanPBWRetraction_include, sub_eq_zero] at hz
  exact (hvalue a ha).symm.trans (hvalue b hb)

/-- A genuine Lie and Cartan inclusion preserving the positive
subalgebras intertwines the corresponding center Cartan projections. -/
theorem leviCartanProjection_natural_of_maps
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {h : Type*} [LieRing h] [LieAlgebra ℂ h]
    (j₀ : h →ₗ⁅ℂ⁆ L) (N : LieSubalgebra ℂ L)
    (f : L →ₗ⁅ℂ⁆ Q.l) (i : h →ₗ⁅ℂ⁆ Q.C.h)
    (hi : (j).comp i = f.comp j₀)
    (hN : ∀ x : N, f (x : L) ∈ Q.leviPositiveRootSubalgebra)
    (F : Subalgebra.center ℂ (U L) →ₐ[ℂ] Subalgebra.center ℂ (U Q.l))
    (hF : ∀ z, (F z).val = Umap f z.val)
    (π : Subalgebra.center ℂ (U L) →ₐ[ℂ] U h)
    (hπ : ∀ z, z.val - Umap j₀ (π z) ∈
      Submodule.span ℂ {u : U L | ∃ (x : N) (v : U L), u = ι ℂ (x : L) * v})
    (p : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z, z.val - Umap j (p z) ∈ J) :
    p.comp F = (Umap i).comp π := by
  have hcomp : (Umap f).comp (Umap j₀) = (Umap j).comp (Umap i) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp, hi]
  ext z
  apply leviCartanRepresentative_unique Q (F z).val _ _ (hp (F z))
  have hm := envelopingMap_mem_positive_left_span f N Q.leviPositiveRootSubalgebra hN (hπ z)
  rw [map_sub, ← hF z, show Umap f (Umap j₀ (π z)) = Umap j (Umap i (π z)) from
    DFunLike.congr_fun hcomp (π z)] at hm
  exact hm

theorem leviCartanProjection_factor_natural
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h N : LieSubalgebra ℂ L) (f : L →ₗ⁅ℂ⁆ Q.l) (i : h →ₗ⁅ℂ⁆ Q.C.h)
    (hi : (j).comp i = f.comp h.incl)
    (hN : ∀ x : N, f (x : L) ∈ Q.leviPositiveRootSubalgebra)
    (F : Subalgebra.center ℂ (U L) →ₐ[ℂ] Subalgebra.center ℂ (U Q.l))
    (hF : ∀ z, (F z).val = Umap f z.val)
    (π : Subalgebra.center ℂ (U L) →ₐ[ℂ] U h)
    (hπ : ∀ z, z.val - Umap h.incl (π z) ∈
      Submodule.span ℂ {u : U L | ∃ (x : N) (v : U L), u = ι ℂ (x : L) * v})
    (p : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z, z.val - Umap j (p z) ∈ J) :
    p.comp F = (Umap i).comp π :=
  leviCartanProjection_natural_of_maps Q h.incl N f i hi hN F hF π hπ p hp

/-- Transport of an opposite Cartan evaluation inside the same reductive
Levi. A comparison fixing the full enveloping centre and carrying the
positive subalgebra to the prescribed one gives the native infinitesimal
character with the corresponding half-sum shift. -/
theorem leviCharacter_of_innerCartanComparison
    {h : Type*} [LieRing h] [LieAlgebra ℂ h] [LieModule.IsTrivial h h]
    (X : Representations.{w} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (i : h →ₗ⁅ℂ⁆ Q.l) (N : LieSubalgebra ℂ Q.l)
    (e : Q.l →ₗ⁅ℂ⁆ Q.l) (c : h →ₗ⁅ℂ⁆ Q.C.h)
    (hc : e.comp i = (j).comp c)
    (hN : ∀ x : N, e (x : Q.l) ∈ Q.leviPositiveRootSubalgebra)
    (hz : ∀ z : Subalgebra.center ℂ (U Q.l), Umap e z.val = z.val)
    (π : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U h)
    (hπ : ∀ z, z.val - Umap i (π z) ∈ Submodule.span ℂ {v : U Q.l |
      ∃ (x : N) (u : U Q.l), v = ι ℂ (x : Q.l) * u})
    (hX : HasInfinitesimalCharacter X.action
      ((cartanEnvelopingEvaluation ((lam + Q.rhoL).comp c.toLinearMap)).comp π)) :
    Q.HasLeviInfinitesimalCharacter X lam := by
  have hcomp : (Umap e).comp (Umap i) = (Umap j).comp (Umap c) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp, hc]
  refine ⟨(Umap c).comp π, ?_, ?_⟩
  · intro z
    have hm := envelopingMap_mem_positive_left_span e N Q.leviPositiveRootSubalgebra hN (hπ z)
    rw [map_sub, hz z, show Umap e (Umap i (π z)) = Umap j (Umap c (π z)) from
      DFunLike.congr_fun hcomp (π z)] at hm
    exact hm
  · change HasInfinitesimalCharacter X.action
      ((cartanEnvelopingEvaluation (lam + Q.rhoL)).comp ((Umap c).comp π))
    have heval : (cartanEnvelopingEvaluation (lam + Q.rhoL)).comp (Umap c) =
        cartanEnvelopingEvaluation ((lam + Q.rhoL).comp c.toLinearMap) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro H
      change cartanEnvelopingEvaluation (lam + Q.rhoL) (Umap c (ι ℂ H)) =
        cartanEnvelopingEvaluation ((lam + Q.rhoL).comp c.toLinearMap) (ι ℂ H)
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, cartanEnvelopingEvaluation_ι,
        cartanEnvelopingEvaluation_ι]
      rfl
    rw [← AlgHom.comp_assoc, heval]
    exact hX

end ClassicalFPP.SectionFour
