import AlgebraicFPP.HighestGradeExterior
import AlgebraicFPP.ConnectedLieMap
import Upq.Aq.CompactMaximum
import Upq.Aq.ExteriorSpectrum
import Upq.Aq.OneDegree

/-! # The determinant of the positive root spaces in the compact case -/

noncomputable section
section
open ClassicalFPP ClassicalFPP.LieCochain Module
open scoped Classical TensorProduct
namespace Upq.Aq
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
  {A : Module.End ℂ V} {B : Module.End ℂ W} {C : Module.End ℂ U} {b c : ℝ}
namespace ExteriorWeight
variable {ι : Type} [Fintype ι] {X : Type} [AddCommGroup X] [Module ℂ X]
  (e : Basis ι ℂ V) (L : V →ₗ[ℂ] W)
  (d : ι → ℂ) (hd : ∀ i, B (L (e i)) = d i • L (e i))
open Finset

include hd in
set_option maxHeartbeats 550000 in
theorem exterior_exact (hL : Function.Surjective L) (hz : ∀ i, (d i).re = 0 → L (e i) = 0)
    (n : ℕ) (f : ↥(⋀[ℂ]^n W) →ₗ[ℂ] X) (hf : f ≠ 0)
    (hb : ∀ (z : ℂ) v, exteriorAction B n v = z • v → f v ≠ 0 →
      (∑ i, max 0 (d i).re) ≤ z.re) :
    n = (univ.filter (fun i ↦ 0 < (d i).re)).card := by
  let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  -- Zero-weight basis vectors die in the quotient. Assigning them
  -- weight −1 leaves the action on the quotient unchanged.
  let w (i : ι) : ℂ := if (d i).re = 0 then -1 else d i
  have hw (i) : B (L (e i)) = w i • L (e i) := by
    by_cases h : (d i).re = 0
    · rw [hz i h,map_zero,smul_zero]
    simpa only [w,if_neg h] using hd i
  obtain ⟨D,he,hD⟩ := exterior_intertwining e L w hw n
  let S := univ.filter (fun i ↦ 0 < (d i).re)
  have hg := HighestGrade.exterior D e w he S n
    (fun i ↦ by by_cases h : (d i).re = 0 <;> simp [w,h])
    (by ext i; by_cases h : (d i).re = 0 <;> simp [S,w,h])
  have hs : (∑ i ∈ S, w i).re = ∑ i, max 0 (d i).re := by
    rw [Complex.re_sum,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : (d i).re = 0 <;> simp [h,w,max_def_lt]
  by_contra hn
  apply hf
  apply (LinearMap.cancel_right (exteriorPower.map_surjective (n := n) hL)).mp
  let F := f.comp (exteriorPower.map n L)
  suffices h : ∀ v, v ∈ LinearMap.ker F from LinearMap.ext fun v ↦ h v
  apply hg.2
  · rw [HighestGrade.wedge,dif_neg (Ne.symm hn)]
    exact Submodule.zero_mem _
  intro z hz v hv
  apply LinearMap.mem_ker.mpr
  by_contra h
  exact hz.not_ge (hs.trans_le (hb z (exteriorPower.map n L v) (by rw [← hD,hv,map_smul]) h))

/-! ## The degree forced by equality in the two weight bounds -/

include hd in
theorem forced_degree (hL : Function.Surjective L) (hz : ∀ i, (d i).re = 0 → L (e i) = 0)
    (n : ℕ) (f : (↥(⋀[ℂ]^n W) ⊗[ℂ] U) →ₗ[ℂ] X) (hf : f ≠ 0)
    (hc : GradeBound C b) (D : Module.End ℂ X)
    (hm : ∀ v w, D (f (v ⊗ₜ[ℂ] w)) =
      f (exteriorAction B n v ⊗ₜ[ℂ] w) + f (v ⊗ₜ[ℂ] C w))
    (hb : ∀ (z : ℂ) v, D v = z • v → v ≠ 0 → b + (∑ i, max 0 (d i).re) ≤ z.re) :
    n = (univ.filter (fun i ↦ 0 < (d i).re)).card := by
  have hg : TensorProduct.curry f ≠ 0 := TensorProduct.curry_injective.ne hf
  apply exterior_exact e L d hd hL hz n _ hg
  intro z v hv hne
  by_contra! hlt
  apply hne
  apply linear_zero hc
  intro t w hw ht
  change f (v ⊗ₜ[ℂ] w) = 0
  by_contra he
  have h := hb (z+t) _ (by
    rw [hm,hv,hw,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,map_smul,map_smul,add_smul]) he
  rw [Complex.add_re] at h
  linarith

end ExteriorWeight
end Upq.Aq
end

open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

open CategoryTheory Rows LieCochain
namespace Parabolic
variable (P : Parabolic G J)
local notation "𝔨" => compactLie G
local notation "𝔥" => P.compactLevi
set_option quotPrecheck false
local notation "𝔳" => (𝔨 ⧸ (𝔥).toSubmodule)
local notation "𝓘" => Fin (p+q)

theorem one_row (hk : p = 0 ∨ q = 0) (i j : 𝓘) : i.val < p ↔ j.val < p := by
  rcases hk with h|h <;> omega

theorem compact_all (hk : p = 0 ∨ q = 0) (x : G.g) : x ∈ compactLie G :=
  G.compact_inclusion_surjective hk x

theorem full_degree (hk : p = 0 ∨ q = 0) :
    P.N.degree = Module.finrank ℂ P.N.radical.V := by
  have he : LinearMap.range G.pair.inclusion.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (G.compact_inclusion_surjective hk)
  rw [RelativeNormalizedInductionData.degree,he,inf_top_eq]
  exact LinearMap.finrank_range_of_inj P.N.radical_injective

def rad (hk : p = 0 ∨ q = 0) : P.N.radical.V →ₗ[ℂ] (𝔳) :=
  P.compactLevi.toSubmodule.mkQ.comp (P.N.radicalEmbedding.codRestrict
    (compactLie G).toSubmodule (fun _ ↦ compact_all hk _))

open UnitaryMatrixCoordinates.BlockInductionCoordinates.RelativeCoordinates (relative_kernel_iff) in
theorem rad_injective (hk : p = 0 ∨ q = 0) : Function.Injective (P.rad hk) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hm := (Submodule.Quotient.mk_eq_zero _).mp
    (show (⟨P.N.radicalEmbedding v,compact_all hk _⟩ : compactLie G) ∈
      LinearMap.ker P.compactLevi.toSubmodule.mkQ from hv)
  let y : P.levi := ⟨P.N.radicalEmbedding v,(P.mem_compactLevi _).mp hm⟩
  have hz : y = 0 := (P.project_into y).symm.trans
    ((relative_kernel_iff (N := P.N) (P.into y)).mpr ⟨v,rfl⟩)
  exact P.N.radical_injective ((congrArg Subtype.val hz).trans (map_zero _).symm)

theorem rad_action (hk : p = 0 ∨ q = 0) (x : P.compactLevi) (v : P.N.radical.V) :
    P.rad hk (P.N.radical.action (P.into (P.inLevi x)) v) =
      quotientAdjointLieHom P.compactLevi x (P.rad hk v) := by
  let a : compactLie G := ⟨P.N.radicalEmbedding v,compact_all hk _⟩
  change P.compactLevi.toSubmodule.mkQ _ = P.compactLevi.toSubmodule.mkQ ⁅x.val,a⁆
  exact congrArg P.compactLevi.toSubmodule.mkQ (Subtype.ext (P.N.radical_action _ v))

private theorem volume_of_injection {U W α : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ U] {d : ℕ} (hd : d = Module.finrank ℂ U)
    {f : U →ₗ[ℂ] W} (hf : Function.Injective f) (D : α → Module.End ℂ U) (E : α → Module.End ℂ W)
    (he : ∀ x v, f (D x v) = E x (f v)) (c : α → ℂ) (hc : ∀ x, c x = LinearMap.trace ℂ U (D x)) :
    ∃ a : ⋀[ℂ]^d W, a ≠ 0 ∧ ∀ x, exteriorAction (E x) d a = c x • a := by
  subst d
  let d := Module.finrank ℂ U
  have : Nontrivial (↥(⋀[ℂ]^d U)) :=
    Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0) (by rw [exteriorPower.finrank_eq,Nat.choose_self])
  obtain ⟨v,hv⟩ := exists_ne (0 : ↥(⋀[ℂ]^d U))
  refine ⟨exteriorPower.map d f v, (map_ne_zero_iff _ (exteriorPower.map_injective_field hf)).mpr hv, fun x ↦ ?_⟩
  rw [hc,← exteriorAction_natural f (D x) (E x) (he x),topExteriorAction_eq_trace,map_smul]

theorem volume (hk : p = 0 ∨ q = 0) :
    ∃ a : ⋀[ℂ]^P.N.degree (𝔳), a ≠ 0 ∧
      ∀ x : P.compactLevi, relativeExteriorAction P.compactLevi P.N.degree x a =
        P.N.determinant.differential (P.into (P.inLevi x)) • a := by
  exact volume_of_injection (P.full_degree hk) (P.rad_injective hk)
    (fun x ↦ P.N.radical.action (P.into (P.inLevi x))) (quotientAdjointLieHom P.compactLevi)
    (P.rad_action hk) _ (fun x ↦ P.N.determinant_apply (P.into (P.inLevi x)))

/-! ## Concentration for the extremal compact type -/

def slope (j : ℕ) : ℤ := -(j : ℤ)
theorem slope_anti : Antitone slope := by intro i j h; unfold slope; omega

def diff (a : 𝓘 × 𝓘) : ℂ := P.weights slope a.1 - P.weights slope a.2

theorem diff_pos (a : 𝓘 × 𝓘) :
    0 < (P.diff a).re ↔ P.layout.block a.1 < P.layout.block a.2 := by
  simp only [diff,weights,slope,Complex.sub_re,Complex.neg_re,Complex.natCast_re,Int.cast_neg,Int.cast_natCast,
    sub_pos,neg_lt_neg_iff,Nat.cast_lt,Fin.lt_def]

theorem slope_card (hk : p = 0 ∨ q = 0) :
    (Finset.univ.filter (fun a ↦ 0 < (P.diff a).re)).card = P.N.degree := by
  rw [P.degree_card]
  change _ = Fintype.card {a : 𝓘 × 𝓘 // P.layout.compactRoot a.1 a.2}
  symm
  apply Fintype.card_of_subtype
  intro a
  rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _),diff_pos]
  exact ⟨fun h ↦ ⟨one_row hk _ _,h⟩,And.right⟩

theorem killed (i j : 𝓘) (h : (P.diff (i,j)).re = 0) :
    P.compactLevi.toSubmodule.mkQ (Rows.unit G i j) = 0 := by
  have he : P.layout.block i = P.layout.block j := by
    apply Fin.ext
    simpa only [diff,weights,slope,Int.cast_neg,Int.cast_natCast,Complex.sub_re,
      Complex.neg_re,Complex.natCast_re,sub_eq_zero,neg_inj,Nat.cast_inj] using h
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (P.mem_compactLevi _).mpr
  rw [P.levi_entries,Rows.unit_single]
  exact matrixSupportedLie_single (fun u v ↦ P.layout.block u = P.layout.block v)
    (fun _ _ _ ↦ Eq.trans) i j he _

theorem supported_degree (hk : p = 0 ∨ q = 0)
    (T : Representations.{0} (Rows.pair G)) {Z : Representations.{0} P.pair} (hz : P.character Z)
    (hT : GradeBound (T.action (P.central slope).val) (P.chargeWeight slope).re) (j : ℕ)
    (h : CompactRelative.Admits P.compactAtLevi P.compactLevi
      (Representations.restrictCompact P.compactRestriction T)
      (P.N.stage.restrictAmbientToCompact.obj (P.N.normalizedCoinductionFunctor.obj Z)) j) :
    j = P.N.degree := by
  obtain ⟨f,hf,he⟩ := h
  rw [← P.slope_card hk]
  refine ExteriorWeight.forced_degree (B := quotientAdjointLieHom P.compactLevi (P.central slope))
    (Matrix.stdBasis ℂ (𝓘) (𝓘)) P.compactQuotient P.diff (P.quotient_weight slope)
    P.compactQuotient_onto ?_ j f hf hT
    ((P.N.normalizedCoinductionFunctor.obj Z).action (P.centralUpper slope).val) (he _) ?_
  · rintro ⟨i,k⟩ h₀
    rw [Matrix.stdBasis_eq_single]
    exact P.killed i k h₀
  intro w v hv hn
  have hu := P.bound_below slope slope_anti hz w v hv hn
  rw [P.totalShift_eq slope slope_anti] at hu
  exact hu

section
/-! ## Realization of a compact highest-weight representation -/

variable {X Y : Representations.{0} G.pair} {Z : Representations.{0} P.pair}

theorem occurs_compact (hk : p = 0 ∨ q = 0) (hz : P.character Z)
    [FiniteDimensional ℂ X.V]
    (hv : ∃ v : X.V, v ≠ 0 ∧ ∀ x : P.levi, X.action x.val v =
      P.layout.traces (G.coords.lie x.val) • v)
    (hT : GradeBound (X.action (P.central slope).val.val) (P.chargeWeight slope).re) :
    Nontrivial (G.pair.compactRestrictionFunctor.obj X ⟶
      G.pair.compactRestrictionFunctor.obj ((P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z)) := by
  let T := G.pair.compactRestrictionFunctor.obj X
  let : FiniteDimensional ℂ T.V := inferInstanceAs (FiniteDimensional ℂ X.V)
  obtain ⟨a,ha,ha'⟩ := P.volume hk
  obtain ⟨v,hv,hx⟩ := hv
  obtain ⟨σ,hσ,he⟩ := P.lift_exists Z
  have : Nontrivial Z.V := Module.nontrivial_of_finrank_eq_succ hz.1
  obtain ⟨w,hw⟩ := exists_ne (0 : Z.V)
  have hn : σ w ≠ 0 := fun h ↦ hw ((hσ w).symm.trans ((congrArg _ h).trans (map_zero _)))
  refine P.in_one_degree (P.N.normalizedCoinductionFunctor.obj Z) T P.N.degree a v (σ w) ha hv hn
    (fun x ↦ ⟨_,_,ha' x,hx (P.inLevi x),?_⟩) (P.supported_degree hk T hz hT)
  refine (he (P.inLevi x) _).trans ?_
  change σ (P.normalized Z (P.inLevi x) w) = _
  rw [P.normalized_apply,hz.2.1,map_add,map_smul,map_smul,add_smul,add_comm]

open Representations CompactProduct

theorem isomorphic (hk : p = 0 ∨ q = 0) (hi : X.IsIrreducible)
    (hj : Nontrivial Y.V → Y.IsIrreducible)
    (ho : Nontrivial (G.pair.compactRestrictionFunctor.obj X ⟶ G.pair.compactRestrictionFunctor.obj Y)) :
    Nonempty (X ≅ Y) := by
  obtain ⟨f,hf⟩ := exists_ne
    (0 : G.pair.compactRestrictionFunctor.obj X ⟶ G.pair.compactRestrictionFunctor.obj Y)
  let F : X.V →ₗ[ℂ] Y.V := linearMap (X := G.pair.compactRestrictionFunctor.obj X)
    (Y := G.pair.compactRestrictionFunctor.obj Y) f
  have hn : F ≠ 0 := fun h ↦ hf (hom_ext (h.trans (linearMap_zero _ _).symm))
  have he (x : G.g) (v : X.V) : F (X.action x v) = Y.action x (F v) :=
    (morphism_intertwines f).1 (⟨x,compact_all hk x⟩ : compactLie G) v
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hn
  let := finiteTangent G.pair
  exact CompactFactor.iso_of_nonzero_lie_map (connectedPair G) X Y hi
    (hj (nontrivial_of_ne _ _ hv)) F hn he
end

end Parabolic
end Upq.Aq

end
