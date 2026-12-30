import Upq.Resolvent

/-! # Comparison of two forms of possibly deficient rank

The parameter $d$ goes from zero to infinity. The factors $G+d$ and
$P+(m+d)(G+d)$ need only be invertible before passage to the quotient.
-/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The common comparison used in the first-row and intermediate-row arguments. -/
theorem comparison {H P G : Module.End ℂ V} {m : ℝ} (hh : H.IsSymmetric)
    (hp : (H * P).IsSymmetric) (hk : (H * G).IsSymmetric)
    (hg : ∀ d : ℝ, 0 ≤ d → Function.Surjective ⇑(G + (d : ℂ) • (1 : Module.End ℂ V)))
    (he : ∀ d : ℝ, 0 ≤ d → Function.Surjective ⇑(P + ((m+d : ℝ) : ℂ) •
      (G + (d : ℂ) • (1 : Module.End ℂ V))))
    (h₀ : ∀ x y, G y = P x → 0 ≤ (⟪H (P x),y⟫_ℂ).re + m * (⟪H (P x),x⟫_ℂ).re) :
    (H * P).IsPositive := by
  let a (t : ℝ) := max (1-t) 0
  let b (t : ℝ) := max t 0
  have ha : Continuous a := (continuous_const.sub continuous_id').max continuous_const
  have hb : Continuous b := continuous_id'.max continuous_const
  let D (t : ℝ) := (a t : ℂ) • toContinuousLinearMap G +
    (b t : ℂ) • (1 : V →L[ℂ] V)
  have hc : Continuous D := ((Complex.continuous_ofReal.comp ha).smul continuous_const).add
    ((Complex.continuous_ofReal.comp hb).smul continuous_const)
  have ho (t) : Function.Surjective (D t) := by
    by_cases ht : t < 1
    · exact pencil_onto (lt_max_of_lt_left (sub_pos.mpr ht)) (le_max_right t 0) hg
    · have hz : a t = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))
      have hpos : 0 < b t := lt_max_of_lt_left (lt_of_lt_of_le zero_lt_one (le_of_not_gt ht))
      intro x
      refine ⟨(b t : ℂ)⁻¹ • x,?_⟩
      simp only [D,hz,Complex.ofReal_zero,zero_smul,zero_add,_root_.smul_apply,
        one_apply_eq_self,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  obtain ⟨R,hr,hr'⟩ := continuous_solve D hc ho
  let T (t : ℝ) := (a t : ℂ)^2 • (R t * P) + ((m*a t+b t : ℝ) : ℂ) • (1 : Module.End ℂ V)
  have h₁ : T 1 = 1 := by simp [T,a,b]
  have hs (t : ℝ) : (H * P * T t).IsSymmetric := by
    have hd : (H * ((a t : ℂ) • G + (b t : ℂ) • (1 : Module.End ℂ V))).IsSymmetric := by
      rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one]
      exact (hk.smul (by simp)).add (hh.smul (by simp))
    have hres := symmetric_resolvent (R := R t) hp hd (hr' t)
    unfold T
    rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one]
    exact (hres.smul (by simp)).add (hp.smul (by simp))
  refine cancel_path hp T ?_ (fun t _ ↦ hs t) ?_ ?_ h₁
  · have hp' := P.continuous_of_finiteDimensional.comp (continuous_snd (X := ℝ))
    have hR := hr.comp (continuous_fst.prodMk hp')
    exact ((((Complex.continuous_ofReal.comp ha).comp continuous_fst).pow 2).smul hR).add
      (((Complex.continuous_ofReal.comp (((continuous_const (y := m)).mul ha).add hb)).comp
        continuous_fst).smul continuous_snd)
  · intro t ht
    rcases ht.2.eq_or_lt with rfl|ht'
    · rw [h₁]
      exact Function.surjective_id
    · exact resolvent_onto (lt_max_of_lt_left (sub_pos.mpr ht')) (le_max_right t 0) hg he (hr' t)
  · refine ⟨hs 0,fun x ↦ ?_⟩
    have hy : G (R 0 (P x)) = P x := by
      simpa [D,a,b] using hr' 0 (P x)
    change 0 ≤ (⟪(H * P * T 0) x,x⟫_ℂ).re
    rw [Module.End.mul_apply,hp]
    simp only [T,a,b,sub_zero,max_self,max_eq_left zero_le_one,Complex.ofReal_one,
      one_pow,one_smul,mul_one,add_zero,LinearMap.add_apply,LinearMap.smul_apply,
      Module.End.one_apply,Module.End.mul_apply,inner_add_left,inner_smul_left,
      Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul]
    rw [← inner_conj_symm (R 0 (P x)) (H (P x)),Complex.conj_re,
      ← inner_conj_symm x (H (P x)),Complex.conj_re]
    exact h₀ x _ hy

end Upq.Hermitian
