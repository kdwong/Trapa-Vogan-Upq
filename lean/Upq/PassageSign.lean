import Upq.Comparison

/-! # A comparison for the two passages of a marked row -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {G H K P F : Module.End ℂ V} {m : ℝ}

omit [FiniteDimensional ℂ V] in
/-- Congruence by $K^{-1}P+mI$. -/
theorem passage_congruence (hG : G.IsSymmetric) (hm : m ≠ 0) (hF : (G*F).IsPositive)
    (hf : ∀ x y, K y = P x → F (y + (m:ℂ) • x) = y)
    {x u y v : V} (hx : K y = P x) (hu : K v = P u) :
    ⟪G y,u⟫_ℂ = ⟪x,G v⟫_ℂ ∧ 0 ≤ (⟪G y,y⟫_ℂ).re + m * (⟪G y,x⟫_ℂ).re := by
  constructor
  · have h := hF.1 (y + (m:ℂ) • x) (v + (m:ℂ) • u)
    rw [Module.End.mul_apply,Module.End.mul_apply,hf x y hx,hf u v hu,
      inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hG y v] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hm) (add_left_cancel h)
  · have h : 0 ≤ (⟪(G*F) (y + (m:ℂ) • x),y + (m:ℂ) • x⟫_ℂ).re := hF.2 _
    rwa [Module.End.mul_apply,hf x y hx,inner_add_right,inner_smul_right,
      Complex.add_re,Complex.re_ofReal_mul] at h

/-- Lemma 10.3 for a possibly degenerate opposition form $G$. -/
theorem passage_sign (hg : G.IsSymmetric) (hs : (G*K).IsSymmetric) (hm : m ≠ 0)
    (hk : ∀ d : ℝ, 0 ≤ d → Function.Surjective ⇑(K + (d : ℂ) • (1 : Module.End ℂ V)))
    (he : ∀ d : ℝ, 0 ≤ d → Function.Surjective ⇑(P + ((m+d : ℝ) : ℂ) •
      (K + (d : ℂ) • (1 : Module.End ℂ V))))
    (hf : ∀ x, P (F x) + (m:ℂ) • K (F x) = P x)
    (hp : (G*F).IsPositive) :
    ∃ H : Module.End ℂ V, H.IsSymmetric ∧ H*K = G ∧ (H*P).IsPositive := by
  have ho : Function.Surjective K := by simpa using hk 0 le_rfl
  have hi : Function.Injective ⇑(P + (m:ℂ) • K) := by
    apply LinearMap.injective_iff_surjective.mpr
    simpa using he 0 le_rfl
  have h (x y) (hxy : K y = P x) : F (y+(m:ℂ) • x) = y := by
    apply hi
    rw [LinearMap.add_apply,LinearMap.smul_apply,hf,map_add,map_smul,← hxy]
    rfl
  let e := LinearEquiv.ofBijective K ⟨LinearMap.injective_iff_surjective.mpr ho,ho⟩
  let H := G ∘ₗ e.symm.toLinearMap
  have hH (x) : H (K x) = G x := congrArg G (e.symm_apply_apply x)
  have hh : H.IsSymmetric := by
    intro x y
    obtain ⟨x,rfl⟩ := ho x
    obtain ⟨y,rfl⟩ := ho y
    rw [hH,hH,hg,← hg (K x) y]
    exact (hs x y).symm
  have hq : (H*P).IsSymmetric := by
    intro x u
    obtain ⟨y,hy⟩ := ho (P x)
    obtain ⟨v,hv⟩ := ho (P u)
    rw [Module.End.mul_apply,Module.End.mul_apply,← hy,← hv,hH,hH]
    exact (passage_congruence hg hm hp h hy hv).1
  refine ⟨H,hh,LinearMap.ext hH,comparison hh hq (by rwa [show H*K = G from LinearMap.ext hH])
    hk he ?_⟩
  intro x y hxy
  rw [← hxy,hH]
  exact (passage_congruence hg hm hp h hxy hxy).2

end Upq.Hermitian
