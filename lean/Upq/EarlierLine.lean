import Upq.UnitLineLimit

/-! # A negative joint eigenvalue persists on the left -/

noncomputable section
open LinearMap Module.End Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {A B : ℝ → Module.End ℂ V} {M : Module.End ℂ V} {s t : ℝ} {x v : V}
namespace Crossing

variable (h : Crossing A B M)
include h

theorem earlier_vector (hv : UnitLine (A t) (B t) v) (ha : square (A t) v ≤ 0)
    (hs : s < t) :
    ∃ x, UnitLine (A s) (B s) x ∧ square (A s) x < 0 ∧
      square M v ≤ Module.finrank ℂ V * crossingPair (M v) v x := by
  have hp := h.strict v hv.1
  obtain ⟨x,hx,he⟩ := choose_joint (h.left s) (h.right s) (h.comm s) (M v) v hp
  have hp' := pos_of_mul_pos_right (hp.trans_le he) (Nat.cast_nonneg _)
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hs) hp'
  rw [← h.slope_identity hv hx] at hn
  exact ⟨x,hx,lt_of_lt_of_le
    (sub_neg.mp (neg_of_mul_neg_left hn (sq_nonneg _))) ha,he⟩

omit h [FiniteDimensional ℂ V] in
theorem pair_limit {w : V} {y : ℕ → V} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i ↦ crossingPair w v (y i)) atTop (𝓝 (crossingPair w v x)) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds.inner hy).mul (hy.inner tendsto_const_nhds))

omit [FiniteDimensional ℂ V] in
theorem equal_value (hv : UnitLine (A t) (B t) v) (hx : UnitLine (A t) (B t) x)
    (hp : 0 < crossingPair (M v) v x) : square (B t) x = square (B t) v := by
  have hne : ⟪x,v⟫_ℂ ≠ 0 := by
    intro he
    simp [crossingPair,he] at hp
  have hh := h.right t x v
  rw [hx.2.2,hv.2.2,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hh
  exact Complex.ofReal_injective (mul_right_cancel₀ hne hh)

end Crossing
end Upq.Hermitian
