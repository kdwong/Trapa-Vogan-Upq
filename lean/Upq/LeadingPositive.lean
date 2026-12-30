import Upq.QuadraticZero

/-! # Positive leading form from a positive crossing and regularity above it -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {B C H : Module.End ℂ V} {r : ℕ → ℝ} {y : ℕ → V} {w : V}

theorem leading_positive (R : ℝ → Module.End ℂ V) (hh : H.IsSymmetric) (hb : B.IsPositive)
    (hs : ∀ s, (R s).IsSymmetric)
    (he : ∀ s v, R s v = B v + (s:ℂ) • C v + (s:ℂ)^2 • H v)
    (hd : ∀ v, B v = 0 → H v ≠ 0 → 0 < (⟪C v,v⟫_ℂ).re)
    (hk : ∀ s, ker H ≤ ker (R s)) (hr : ∀ s, 0 < s → ker (R s) ≤ ker H) :
    H.IsPositive := by
  let q : Module.End ℂ V → V → ℝ := fun P v ↦ (⟪P v,v⟫_ℂ).re
  have hq (P) : Continuous (q P) :=
    Complex.continuous_re.comp ((LinearMap.continuous_of_finiteDimensional P).inner continuous_id)
  have h₁ (v) (hv : v ∈ directions (ker H)) (hv' : q B v = 0) : 0 < q C v :=
    hd v (null hb hv') (direction_not_mem hv)
  have eqn (s : ℝ) (v) : (⟪R s v,v⟫_ℂ).re = q B v + s*q C v + s^2*q H v := by
    rw [he,inner_add_left,inner_add_left,inner_smul_left,inner_smul_left,map_pow,
      Complex.conj_ofReal,← Complex.ofReal_pow,Complex.add_re,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  refine ⟨hh,fun x ↦ ?_⟩
  by_contra! hn
  obtain ⟨u,hu,he'⟩ := negative_direction hh le_rfl hn
  obtain ⟨s,hpos,hp,v,hv,hv'⟩ := quadratic_zero (compact_directions (ker H))
    (hq B) (hq C) (hq H) (fun y _ ↦ hb.2 y) h₁ hu he'
  have hR : (R s).IsPositive := by
    refine ⟨hs s,fun w ↦ ?_⟩
    by_contra! hw
    obtain ⟨y,hy,hy'⟩ := negative_direction (hs s) (hk s) hw
    exact (hp y hy).not_gt ((eqn s y) ▸ hy')
  exact direction_not_mem hv (hr s hpos (null hR ((eqn s v).trans hv')))

end Upq.Hermitian
