import Upq.DualCover

/-! # Solvability for the old dual polynomial at degree zero -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order

theorem smaller_cover (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (hq : Opposition.polynomial (dual D) a) : A.DualCover L a := by
  intro s hs w hw
  let T := A.Q L a + (s:ℂ) • (1 : Module.End ℂ L.Bundle)
  have ht (v : L.Bundle) (hv : v ∈ L.contragredient.weight A.γ) :
      T v ∈ L.contragredient.weight A.γ :=
    Submodule.add_mem _ (A.Q_weight hl hv _) (Submodule.smul_mem _ _ hv)
  have hk (v : L.Bundle) (hv : v ∈ L.contragredient.weight A.γ)
      (he : A.H L.contragredient (T v) = 0) : A.H L.contragredient v = 0 := by
    have hz := congrArg (fun y ↦ (⟪y,v⟫_ℂ).re) he
    simp only [T,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,map_smul,
      inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,
      inner_zero_left,Complex.zero_re] at hz
    have hn := hp _ ha _ hl.contragredient
    apply hn.null ha hl.contragredient hv
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; linarith [Q_sign ha hl hq hv]) hs)
      (hn _ hv)
  obtain ⟨v,hv,he⟩ := Hermitian.solve_on_image ht hk hw
  exact ⟨v,hv,by rw [map_sub]; exact sub_eq_zero.mpr he⟩

end Order
end Upq.Angular
