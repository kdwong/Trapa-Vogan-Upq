import Upq.Aq.Independence
import Upq.TraceScalar

/-! # The scalar of a form with the coefficient adjoint identities -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Aq
open Angular

variable {q : ℕ} {A : Order q} {D : Rows} {C : Coeff q}
  {L M : Space q} {H K : Sesqui C.V}

namespace Coeff

theorem adj_sub (a : ℂ) (h : C.Adjoint H) (k : C.Adjoint K) : C.Adjoint (H - a • K) := by
  constructor
  · intro i j x y
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,h.lower,k.lower]
  · intro z i j x y
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,h.poly,k.poly]

theorem zero_of_radical (h : C.Adjoint H) (hs : C.Simple)
    {x : C.V} (hne : x ≠ 0) (hx : ∀ y, H x y = 0) : H = 0 := by
  let S := LinearMap.ker H
  have he (v) : v ∈ S ↔ ∀ w, H v w = 0 :=
    ⟨fun hv w ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w,
     fun hv ↦ LinearMap.mem_ker.mpr (LinearMap.ext hv)⟩
  apply LinearMap.ker_eq_top.mp
  apply hs.2 _ _ (S.ne_bot_iff.mpr ⟨x,(he _).mpr hx,hne⟩)
  constructor
  · intro i j v hv
    exact (he _).mpr fun w ↦ (h.lower i j v w).trans ((he _).mp hv _)
  · intro z i j v hv
    exact (he _).mpr fun w ↦ (h.poly z i j v w).trans ((he _).mp hv _)

theorem Positive.trace (hp : C.Positive K) {S : L.V →ₗ[ℂ] C.V} (hs : S ≠ 0) :
    0 < (tracePair L K S S).re := by
  exact tracePair_positive L hp hs

end Coeff

namespace Correspondence

variable (U : Correspondence A C) (ha : A.Presents D)
  {T : M.V →ₗ[ℂ] C.V} {S : L.V →ₗ[ℂ] C.V}

include ha in
theorem orthogonal (hk : C.Adjoint K) (ht : T ∈ M.intertwiners C.D)
    (h : ∀ (L : Space q), L.Rational → ∀ S x, U.represents L S x →
      ∀ f ∈ M.intertwiners L.E, tracePair M K T (S.comp f) = 0)
    (u : M.V) (v : C.V) : K (T u) v = 0 := by
  obtain ⟨w,hw⟩ := U.total U ha v
  suffices ∀ y ∈ U.relation U, K (T u) y.1 = 0 from this _ hw
  intro y hy
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨L,hl,x,S,_,hs,_,b,rfl⟩ := ha
    obtain ⟨f,hf,he⟩ := rieszMap hk hl (U.lower hs) ht
    have hz : f = 0 := by
      apply trace_zero
      simp only [he]
      simpa only [tracePair_apply,comp_apply] using h L hl S x hs f hf
    exact (he u b).symm.trans (by simp [hz])
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
  | smul _ _ _ h => simp [h]

include ha in
theorem one_line (hm : M.Simple A.γ) {x y : M.V} (hx : x ≠ 0)
    {R : M.V →ₗ[ℂ] C.V} (ht : U.represents M T x) (hr : U.represents M R y) :
    ∃ a : ℂ, R = a • T := by
  let v : M.weight A.γ := ⟨x,U.weight ht⟩
  have hne : v ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v hne).mp
    (Space.External.highestLine hm) ⟨y,U.weight hr⟩
  have hy : c • x = y := congrArg Subtype.val hc
  subst y
  let P := R - conj c • T
  have he : P ∈ M.intertwiners C.D :=
    (M.intertwiners C.D).sub_mem (U.lower hr) ((M.intertwiners C.D).smul_mem _ (U.lower ht))
  suffices P = 0 from ⟨_,sub_eq_zero.mp this⟩
  apply LinearMap.ext
  intro u
  refine U.separated ha (x := P u) ?_
  apply U.orthogonal ha U.adj he
  intro L hl S z hs f hf
  have hf' := U.natural hl hm.rational _ _ hs f hf
  have ht' := U.trace hm.rational ht hf'
  have hr' := U.trace hm.rational hr hf'
  have h₁ : tracePair M U.H R (S.comp f) = c * tracePair M U.H T (S.comp f) := by
    rw [hr',ht',inner_smul_right]
  simpa only [P,tracePair_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,
    map_smulₛₗ,starRingEnd_self_apply,smul_eq_mul,sum_sub_distrib,← mul_sum] using
    sub_eq_zero.mpr h₁

include ha in
theorem proportional (hk : C.Adjoint K) (hs : K.IsSymm) (hp : C.Positive K) :
    ∃ a : ℝ, 0 < a ∧ U.H = (a:ℂ) • K := by
  obtain ⟨M,hm,x,T,ht,hpos,hreal⟩ := U.lowest ha
  have hx : x ≠ 0 := by
    intro he
    rw [U.trace hm.rational ht ht,he,inner_zero_right,Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  have ht₀ : T ≠ 0 := fun h ↦ by simp [h] at hpos
  have hk₀ := hp.trace (L := M) ht₀
  let a := (tracePair M U.H T T).re / (tracePair M K T T).re
  have he : tracePair M U.H T T = (a:ℂ) * tracePair M K T T := by
    apply Complex.ext <;> simp [hreal,trace_real hs T,a,div_mul_cancel₀ _ hk₀.ne']
  let J := U.H - (a:ℂ) • K
  have hj : C.Adjoint J := Coeff.adj_sub _ U.adj hk
  have hz : tracePair M J T T = 0 := by
    simpa only [J,tracePair_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      sum_sub_distrib,← mul_sum] using sub_eq_zero.mpr he
  obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp ht₀
  refine ⟨a,div_pos hpos hk₀,sub_eq_zero.mp (Coeff.zero_of_radical hj U.simple hu ?_)⟩
  apply U.orthogonal ha hj (U.lower ht)
  intro L hl S z hS f hf
  obtain ⟨b,hb⟩ := U.one_line ha hm hx ht (U.natural hl hm.rational _ _ hS f hf)
  rw [hb]
  simpa only [tracePair_apply,LinearMap.smul_apply,map_smul,smul_eq_mul,← mul_sum] using
    congrArg (b * ·) hz |>.trans (mul_zero b)

end Correspondence
end Upq.Aq
