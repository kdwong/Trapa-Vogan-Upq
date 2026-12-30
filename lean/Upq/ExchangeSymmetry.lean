import Upq.HighestExchange

/-! # The individual exchanges preserve the highest projection -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq

theorem Hermitian.spectral_symmetric {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {A : Module.End ℂ V}
    (h : A.IsSymmetric) (f : ℝ → ℝ) : (spectral h f).IsSymmetric := by
  intro x y
  rw [spectral_apply,spectral_apply,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left,inner_smul_left,Complex.conj_ofReal,inner_conj_symm,
    inner_smul_right,inner_smul_right,mul_comm (⟪x,_⟫_ℂ)]

namespace Angular.Space
variable {n : ℕ} {L : Space n} {γ : Weight n} {w : L.V}

theorem exchange_symmetric (L : Space n) (γ : Weight n) (i j : Fin n) (t : ℝ) :
    (L.exchange γ i j t).IsSymmetric :=
  Hermitian.spectral_symmetric (isSymmetric_adjoint_mul_self _) _

theorem highest_projection (hl : L.Rational) (ha : Antitone γ) (hw : w ∈ L.weight γ)
    (hk : ∀ i j, i < j → L.E i j w = 0) {i j : Fin n} (hij : i ≠ j)
    (t : ℝ) (v : L.V) : ⟪w,L.exchange γ i j t v⟫_ℂ = ⟪w,v⟫_ℂ := by
  rw [← L.exchange_symmetric,highest_fixed hl ha hw hk hij]

end Angular.Space
end Upq
