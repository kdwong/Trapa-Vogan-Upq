import Upq.ConeTerminal

/-! # Reconstruction of the two line characters -/

noncomputable section
open ClassicalFPP Equiv Module
namespace Upq.Angular.Cone
open Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M : Representations.{0} G.pair}
    {γ : Weight n} {ν μ : Fin n → ℝ} {σ : Perm (Fin n)} {a : Axes p n} {i : Fin n}
    {B : Metric M.V} {f g : M.V →ₗ[ℂ] ℂ} {u : ℕ → ℕ → ℂ}

namespace Terminal
variable (h : Terminal M a i (γ i) (μ i) g)
include h

theorem lines (hp : n ≤ p) (hi : (σ.symm i).val + 1 = n) (v : M.V) :
    g (a.X (G.units M) i i v) = (Axes.hol γ μ σ p i : ℂ) * g v ∧
    g (a.Y (G.units M) i i v) = (Axes.anti γ μ σ p i : ℂ) * g v ∧
    g (a.N (G.units M) i i v) = 0 := by
  have hc : g (a.H (G.units M) i i v + Axes.D (G.units M) i i v) =
      (γ i : ℂ) * g v := h.circle v
  have hx := h.rising 0 v
  have hy := h.falling 0 v
  rw [if_pos rfl] at hx
  rw [if_pos rfl,dual,LinearMap.neg_apply,map_neg] at hy
  change g (a.B (G.units M) i i v) = g (a.H (G.units M) i i v) + _ at hx
  change g (a.C (G.units M) i i v) = -g (a.H (G.units M) i i v) + _ at hy
  rw [(last_weight hp hi γ μ).1,(last_weight hp hi γ μ).2]
  simp only [Axes.X,Axes.Y,Axes.N,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,map_smul,map_add,map_sub,smul_eq_mul] at hc ⊢
  unfold minusHalf at hx
  unfold plusHalf at hy
  push_cast at *
  refine ⟨?_,?_,?_⟩
  · linear_combination (hx + hy + hc)/2
  · linear_combination (hc - hx - hy)/2
  linear_combination (hy - hx - hc)/2

theorem inside_diag (hp : n ≤ p) (hi : (σ.symm i).val + 1 = n)
    {x : AllSlots n (p-n)} (hx : x = pos i ∨ x = neg i ∨ ∃ k, x = rest k) (v : M.V) :
    g (Axial.units a G M x x v) = lineWeight (p-n) σ γ μ x * g v := by
  rcases hx with rfl|rfl|⟨k,rfl⟩
  · rw [lineWeight,Fibre.holomorphic a,Axial.units,Axial.xx,map_smul,map_add,map_add,map_add]
    exact (h.lines hp hi v).1
  · rw [lineWeight,Fibre.antiholomorphic a,Axial.units,Axial.yy,map_smul,map_add,map_sub,map_sub]
    exact (h.lines hp hi v).2.1
  rw [lineWeight,zero_mul,Axial.units,Axial.extra_extra]
  exact h.fixed k k v

theorem inside_off (hp : n ≤ p) (hi : (σ.symm i).val + 1 = n)
    {x y : AllSlots n (p-n)} (hx : x = pos i ∨ x = neg i ∨ ∃ k, x = rest k)
    (hy : y = pos i ∨ y = neg i ∨ ∃ k, y = rest k)
    (hne : x ≠ y) (hle : Isotropic.level σ x ≤ Isotropic.level σ y) (v : M.V) :
    g (Axial.units a G M x y v) = 0 := by
  rcases hx with rfl|rfl|⟨k,rfl⟩ <;> rcases hy with rfl|rfl|⟨l,rfl⟩
  all_goals simp only [Isotropic.level] at hle
  all_goals try contradiction
  all_goals try omega
  · rw [Axial.units,Axial.xy,map_smul,map_sub,map_add,map_sub]
    exact (h.lines hp hi v).2.2
  · have e := h.falling l.succ v
    rw [if_neg (Fin.succ_ne_zero _),add_zero,dual,LinearMap.neg_apply,map_neg] at e
    rw [Axial.units,Axial.x_extra,map_add,LinearMap.add_apply,map_add]
    rw [add_comm]
    exact eq_neg_iff_add_eq_zero.mp e
  · have e := h.rising k.succ v
    rw [if_neg (Fin.succ_ne_zero _),add_zero] at e
    rw [Axial.units,Axial.extra_y,map_smul,map_sub,LinearMap.smul_apply,
      LinearMap.sub_apply,map_smul,map_sub]
    exact (congrArg ((2:ℂ)⁻¹ • ·) (sub_eq_zero.mpr e.symm)).trans (smul_zero _)
  rw [Axial.units,Axial.extra_extra]
  exact h.fixed _ _ v

end Terminal
end Upq.Angular.Cone
end
