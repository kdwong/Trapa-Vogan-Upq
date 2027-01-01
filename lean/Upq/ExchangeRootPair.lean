import Upq.ExchangeRegular
import Upq.ExchangeCompact

/-! # The compact rank-one subalgebra and the inducing functional -/

noncomputable section
open ClassicalFPP Equiv Module
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Transposition Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M N : Representations.{0} G.pair}
  {γ : Weight n} {ν : Fin n → ℝ} {σ τ : Perm (Fin n)} {i j : Fin n}
open CategoryTheory Representations
namespace Angular.Transposition


theorem diagonal_units (a : Axes p n) (G : UnitaryPair p n) (M : Representations.{0} G.pair) :
    TensorPair.MatrixUnits (compactRoot a G M) := by
  intro i j k l v
  have b := Axial.bracket a G M
  have h₁ := b (pos i) (pos j) (pos k) (pos l) v
  have h₂ := b (neg i) (neg j) (neg k) (neg l) v
  have h₃ := b (pos i) (pos j) (neg k) (neg l) v
  have h₄ := b (neg i) (neg j) (pos k) (pos l) v
  simp only [← root_sum,LinearMap.add_apply,map_add]
  simp at h₁ h₂ h₃ h₄
  rw [sub_eq_zero.mp h₃,sub_eq_zero.mp h₄,sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂]
  split_ifs <;> module

private theorem root_bracket {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n → End ℂ V}
    (b : TensorPair.MatrixUnits E) (hn : i ≠ j) (v : V) :
    E i j ((E i i - E j j) v) - (E i i - E j j) (E i j v) = (-2:ℂ) • E i j v := by
  have h₁ := b i j i i v
  have h₂ := b i j j j v
  simp [hn,Ne.symm hn] at h₁ h₂
  rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,sub_eq_iff_eq_add.mp h₁,
    sub_eq_iff_eq_add.mp h₂]
  module

theorem compact_pair (F : G.Flag M γ ν σ) (hn : i ≠ j) (hd : γ j ≤ γ i) :
    RootPair (compactRoot F.a G M i j) (compactRoot F.a G M j i)
      (compactRoot F.a G M i i - compactRoot F.a G M j j) F.ev (Space.diff γ i j) := by
  have b := diagonal_units F.a G M
  refine ⟨?_,root_bracket b hn,?_,?_⟩
  · intro v
    simpa using b i j j i v
  · intro v
    have h := root_bracket b hn.symm v
    rw [← neg_sub (compactRoot F.a G M j j),LinearMap.neg_apply,LinearMap.neg_apply,map_neg,
      neg_sub_neg,← neg_sub,h,← neg_smul,neg_neg]
  intro v
  rw [LinearMap.sub_apply,map_sub,compactRoot,compactRoot,LinearMap.add_apply,
    LinearMap.add_apply,F.compact.1.1,F.compact.1.1,← sub_mul]
  have he : (Space.diff γ i j : ℂ) = (γ i : ℂ) - γ j := by
    rw [← Int.cast_sub,← Int.natAbs_of_nonneg (sub_nonneg.mpr hd),Int.cast_natCast]
    rfl
  rw [he]

end Angular.Transposition
end Upq
end
