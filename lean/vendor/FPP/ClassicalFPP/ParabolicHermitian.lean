import ClassicalFPP.ParabolicSesquilinear

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type v} [AddCommGroup V] [Module ℂ V]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "adj" => complexEnvelopingAdjoint g₀
local notation "c₀" => complexificationConjugation g₀

theorem conjugation_mem_oppositeParabolic {x : 𝔤} (hx : x ∈ Q.q) : c₀ x ∈ Q.oppositeParabolic := by
  let X : Q.q := ⟨x, hx⟩
  let Y := LieSubalgebra.inclusion Q.levi_le_parabolic (Q.projection X)
  let Z := X - Y
  have hz : (Z : 𝔤) ∈ Q.u := (Q.projection_kernel Z).mp (by
    change Q.projection (X - Y) = 0
    rw [map_sub, show Q.projection Y = Q.projection X from Q.projection_levis _, sub_self])
  have e : x = (Y : 𝔤) + (Z : 𝔤) := by
    change (X : 𝔤) = (Y : 𝔤) + ((X : 𝔤) - (Y : 𝔤))
    abel
  rw [e, map_add]
  exact Submodule.mem_sup.mpr
    ⟨_, Q.conjugation_mem_levi (Q.projection X).property, _, Q.conjugation_mem_oppositeRadical hz, rfl⟩

variable (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "d" => (σ.comp Q.oppositeLeviProjection)
local notation "I" => compactLieInducedModule Q.oppositeParabolic d
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic d

private theorem adj_parabolic_smul_generator (a : U Q.q) (v : V) :
    ∃ w, adj (inc Q.q.incl a) • j v = j w := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» X =>
    let Z : Q.oppositeParabolic :=
      ⟨-c₀ (X : 𝔤), Q.oppositeParabolic.neg_mem (Q.conjugation_mem_oppositeParabolic X.property)⟩
    refine ⟨d Z v, ?_⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, complexEnvelopingAdjoint_ι, ← map_neg]
    exact compactLieInducedGenerator_intertwines Q.oppositeParabolic d Z v
  | algebraMap c =>
    refine ⟨conj c • v, ?_⟩
    rw [AlgHom.commutes, complexEnvelopingAdjoint_algebraMap, IsScalarTower.algebraMap_smul, map_smul]
  | add a b ha hb =>
    obtain ⟨v₁, h₁⟩ := ha v
    obtain ⟨v₂, h₂⟩ := hb v
    exact ⟨v₁ + v₂, by rw [map_add, complexEnvelopingAdjoint_add, add_smul, h₁, h₂, map_add]⟩
  | mul a b ha hb =>
    obtain ⟨v₁, h₁⟩ := ha v
    obtain ⟨v₂, h₂⟩ := hb v₁
    exact ⟨v₂, by rw [map_mul, complexEnvelopingAdjoint_mul, mul_smul, h₁, h₂]⟩

private theorem oppositeRadical_smul_generator (a : U Q.oppositeRadical) (v : V) :
    ∃ w, inc Q.oppositeRadical.incl a • j v = j w := by
  have h : Q.oppositeRadical ≤ Q.oppositeParabolic :=
    show Q.oppositeRadical.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_right
  let k := LieSubalgebra.inclusion h
  have hk : inc Q.oppositeRadical.incl = (inc Q.oppositeParabolic.incl).comp (inc k) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp]
    rfl
  rw [hk, AlgHom.comp_apply]
  exact ⟨_, compactLieInducedGenerator_balanced Q.oppositeParabolic d (inc k a) v⟩

set_option backward.isDefEq.respectTransparency false in
/-- An invariant pairing on opposite induction is determined by its
restriction to the two inducing vectors. -/
theorem oppositeEnvelopingPairing_ext {H K : I →ₗ⋆[ℂ] I →ₗ[ℂ] ℂ}
    (hH : ∀ (u : U 𝔤) x y, H (u • x) y = H x (adj u • y))
    (hK : ∀ (u : U 𝔤) x y, K (u • x) y = K x (adj u • y))
    (h : ∀ v w, H (j v) (j w) = K (j v) (j w)) : H = K := by
  have hword (v w : V) (u : U 𝔤) : H (j v) (u • j w) = K (j v) (u • j w) := by
    obtain ⟨t, rfl⟩ := (LieSubalgebra.mulEquiv Q.q Q.oppositeRadical
      Q.isCompl_parabolic_oppositeRadical).surjective u
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_smul, hx, hy]
    | tmul a b =>
      obtain ⟨v', hv'⟩ := Q.adj_parabolic_smul_generator σ a v
      obtain ⟨w', hw'⟩ := Q.oppositeRadical_smul_generator σ b w
      rw [LieSubalgebra.mulEquiv_tmul, mul_smul, hw']
      have eH := hH (adj (inc Q.q.incl a)) (j v) (j w')
      have eK := hK (adj (inc Q.q.incl a)) (j v) (j w')
      rw [complexEnvelopingAdjoint_involutive, hv'] at eH eK
      exact eH.symm.trans ((h v' w').trans eK)
  have hmem (x : I) : x ∈ Submodule.span (U 𝔤) (Set.range j) := by
    rw [compactLieInducedGenerator_span]
    trivial
  have hsecond (v : V) (y : I) : ∀ u : U 𝔤, H (j v) (u • y) = K (j v) (u • y) := by
    induction hmem y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact hword v w
    | zero => intro u; simp
    | add y z _ _ hy hz => intro u; simp only [smul_add, map_add, hy, hz]
    | smul a y _ hy => intro u; rw [← mul_smul]; exact hy (u * a)
  apply LinearMap.ext
  intro x
  induction hmem x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact LinearMap.ext fun y ↦ by simpa only [one_smul] using hsecond v y 1
  | zero => simp only [map_zero]
  | add x z _ _ hx hz => simp only [map_add, hx, hz]
  | smul u x _ hx =>
    apply LinearMap.ext
    intro y
    rw [hH, hK, hx]

set_option backward.isDefEq.respectTransparency false in
/-- The Knapp–Vogan pairing on enveloping induction is Hermitian and
its restriction to the inducing space is the original form. -/
theorem exists_oppositeEnvelopingHermitian (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : b.IsSymm)
    (hb : ∀ (X : Q.l) v w, b (σ X v) w = b v (-σ (Q.leviConjugation X) w)) :
    ∃ H : I →ₗ⋆[ℂ] I →ₗ[ℂ] ℂ, H.IsSymm ∧
      (∀ (v w : V) (u : U 𝔤),
        H (j v) (u • j w) = b v (UniversalEnvelopingAlgebra.lift ℂ σ (Q.envelopingProjection u) w)) ∧
      (∀ (u : U 𝔤) x y, H (u • x) y = H x (adj u • y)) := by
  obtain ⟨H, hcoeff, hH⟩ := Q.exists_oppositeEnvelopingSesquilinear σ b hb
  let K : I →ₗ⋆[ℂ] I →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ conj (H w v))
      (fun _ _ _ ↦ by simp)
      (fun c v w ↦ by
        change conj (H w (c • v)) = conj c * conj (H w v)
        rw [map_smul, smul_eq_mul, map_mul])
      (fun _ _ _ ↦ by simp)
      (fun c v w ↦ by
        change conj (H (c • w) v) = c * conj (H w v)
        rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj])
  have hK (u : U 𝔤) (x y : I) : K (u • x) y = K x (adj u • y) := by
    have e := hH (adj u) y x
    rw [complexEnvelopingAdjoint_involutive] at e
    exact congrArg (starRingEnd ℂ) e.symm
  have hbase (v w : V) : H (j v) (j w) = b v w := by
    simpa only [one_smul, envelopingProjection, ParabolicPBW.projection_one, map_one,
      Module.End.one_apply] using hcoeff v w 1
  have hk : K = H := Q.oppositeEnvelopingPairing_ext σ hK hH (fun v w ↦ by
    change conj (H (j w) (j v)) = H (j v) (j w)
    rw [hbase, hbase]
    exact hs.eq w v)
  refine ⟨H, ⟨fun v w ↦ ?_⟩, hcoeff, hH⟩
  change K w v = H w v
  rw [hk]

end ClassicalFPP.ProperThetaStableParabolic
