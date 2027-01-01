import Upq.ConeAxes

/-! # Differential equations on the last unitary factor -/

noncomputable section
open ClassicalFPP Equiv Module
namespace Upq.Angular.Cone
open Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M : Representations.{0} G.pair}
    {γ : Weight n} {ν μ : Fin n → ℝ} {σ : Perm (Fin n)} {a : Axes p n} {i : Fin n}
    {B : Metric M.V} {f g : M.V →ₗ[ℂ] ℂ} {u : ℕ → ℕ → ℂ}

/-- Restriction of the inducing character to the two isotropic lines and the
residual block. The two column equations are written in orthogonal coordinates. -/
structure Terminal (M : Representations.{0} G.pair) (a : Axes p n) (i : Fin n)
    (b : ℤ) (t : ℝ) (f : M.V →ₗ[ℂ] ℂ) : Prop where
  fixed : Fixed (block M a i) f
  circle : ∀ x, f ((block M a i 0 0 + Axes.D (G.units M) i i) x) = (b : ℂ) * f x
  rising : Rising (block M a i) (column M a i) (minusHalf (p-n) b + t : ℝ) f
  falling : Rising (dual (block M a i)) (row M a i) (plusHalf (p-n) b + t : ℝ) f

theorem last_density (hp : n ≤ p) (hi : (σ.symm i).val + 1 = n) :
    rho n (σ.symm i) + p/2 = (((p-n : ℕ) : ℝ)+1)/2 := by
  have he : ((σ.symm i).val : ℝ) + 1 = n := by exact_mod_cast hi
  rw [rho,Nat.cast_sub hp]
  linarith

theorem last_weight (hp : n ≤ p) (hi : (σ.symm i).val + 1 = n)
    (γ : Weight n) (ν : Fin n → ℝ) :
    Axes.hol γ ν σ p i = (γ i : ℝ)/2 + ν i + ((((p-n : ℕ) : ℝ)+1)/2) ∧
    Axes.anti γ ν σ p i = (γ i : ℝ)/2 - ν i - ((((p-n : ℕ) : ℝ)+1)/2) := by
  unfold Axes.hol Axes.anti
  constructor <;> linarith [last_density hp hi]

theorem terminal (F : G.Flag M γ ν σ) (hp : n ≤ p) (hi : (σ.symm i).val + 1 = n) :
    Terminal M F.a i (γ i) (ν i) F.ev := by
  have hd (v : M.V) :
      F.ev (F.a.B (G.units M) i i v) = F.ev (F.a.H (G.units M) i i v) +
        ((minusHalf (p-n) (γ i) + ν i : ℝ) : ℂ) * F.ev v ∧
      F.ev (F.a.C (G.units M) i i v) = -F.ev (F.a.H (G.units M) i i v) +
        ((plusHalf (p-n) (γ i) + ν i : ℝ) : ℂ) * F.ev v := by
    have hx := F.differential.xx i v
    have hn := F.differential.xy i i v
    have h := F.compact.1.1 i v
    rw [(last_weight hp hi γ ν).1] at hx
    simp only [Axes.X,Axes.N,LinearMap.smul_apply,LinearMap.add_apply,
      LinearMap.sub_apply,map_smul,map_add,map_sub,smul_eq_mul] at hx hn h
    unfold minusHalf plusHalf
    push_cast at *
    constructor
    · linear_combination hx - hn - h
    linear_combination hx + hn
  refine ⟨F.compact.1.2,F.compact.1.1 i,?_,?_⟩
  · intro j v
    cases j using Fin.cases with
    | zero => rw [if_pos rfl]; exact (hd v).1
    | succ k =>
      rw [if_neg (Fin.succ_ne_zero _),add_zero]
      exact (sub_eq_zero.mp ((map_sub F.ev _ _).symm.trans (F.differential.extraY k i v))).symm
  intro j v
  rw [dual,LinearMap.neg_apply,map_neg]
  cases j using Fin.cases with
  | zero => rw [if_pos rfl]; exact (hd v).2
  | succ k =>
    rw [if_neg (Fin.succ_ne_zero _),add_zero]
    exact eq_neg_of_add_eq_zero_right
      ((map_add F.ev _ _).symm.trans (F.differential.xExtra i k v))

theorem Terminal.reflect {b : ℤ} {t : ℝ} (h : Terminal M a i b t f)
    (hc : CompactAction (block M a i) B) (hu : Solution (p-n) b t u)
    (hg : Scales (block M a i) f u g) : Terminal M a i b (-t) g := by
  refine ⟨hg.fixed hc h.fixed,?_,?_,?_⟩
  · apply hg.relation hc _ _ h.circle
    · intro x
      rw [LinearMap.add_apply,LinearMap.add_apply,map_add,hc.tr_commute]
      simp only [tr_apply,map_sum,lower_commute]
    intro x
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,Compact.Split.central _ hc.bracket]
    simp only [Compact.Split.quad_apply,map_sum,lower_commute]
  · rw [← sub_eq_add_neg]
    exact hg.rising hc h.fixed hu (column_bracket M a i) h.rising
  rw [← sub_eq_add_neg]
  exact hg.falling hc h.fixed hu (row_bracket M a i) h.falling

end Upq.Angular.Cone
end
