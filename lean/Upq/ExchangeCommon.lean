import Upq.ExchangeFrame

/-! # Equations for the root spaces common to both parabolics -/

noncomputable section
open Finset Module
namespace Upq.Angular
namespace Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ι : Type} [DecidableEq ι]

namespace Frame
variable {S : Frame ι} {U : ι → ι → End ℂ V} {f : V →ₗ[ℂ] ℂ} {r : ℝ}

/-- Inside either exchanged pair the sum of the old and new
levels is odd. Equal even levels include the residual compact block. -/
def Common (w : ι → ℤ) (i j : ι) : Prop :=
  w i < w j ∨ (w i = w j ∧ w i % 2 = 0 ∧ i ≠ j)

def Kills (w : ι → ℤ) (U : ι → ι → End ℂ V) (f : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ i j, Common w i j → ∀ v, f (U i j v) = 0

variable {w : ι → ℤ}

theorem Kills.step (h : Kills w U f) (hu : TensorPair.MatrixUnits U)
    {a b : ι} (e : w a = w b) (o : w a % 2 = 1) : Kills w U (f.comp (U a b)) := by
  intro i j hij v
  rw [LinearMap.comp_apply,sub_eq_iff_eq_add.mp (hu a b i j v),map_add,h _ _ hij,add_zero,map_sub]
  unfold Common at hij
  split_ifs with h₁ h₂ h₂
  · subst_vars; exfalso; omega
  · subst_vars; rw [h _ _ (.inl (by omega)),map_zero,sub_zero]
  · subst_vars; rw [h _ _ (.inl (by omega)),map_zero,sub_zero]
  simp

omit [DecidableEq ι] in
theorem Kills.iterate {A : End ℂ V} (h : Kills w U f)
    (ha : ∀ g, Kills w U g → Kills w U (g.comp A)) (n : ℕ) :
    Kills w U (f.comp (A ^ n)) := by
  induction n with
  | zero => rw [pow_zero]; exact h
  | succ n ih =>
    rw [pow_succ]; exact ha _ ih

theorem Highest.common (h : S.Highest U f r)
    (hx : w S.a = w S.b) (hy : w S.c = w S.d)
    (ho : w S.a % 2 = 1) (ht : w S.c % 2 = 1) (hf : Kills w U f) :
    Kills w U (h.pair.series 0) := by
  have ha (k : ℕ) : Kills w U (f.comp (h.pair.F ^ k)) :=
    hf.iterate (fun _ hg ↦ hg.step h.bracket hx.symm (hx ▸ ho)) k
  have hb (g : V →ₗ[ℂ] ℂ) (hg : Kills w U g) : Kills w U (g.comp h.pair.K) := by
    intro i j hij v
    change g (S.up U (U i j v)) = 0
    rw [up,LinearMap.add_apply,map_add]
    exact (congrArg₂ (· + ·) (hg.step h.bracket hx ho i j hij v)
      (hg.step h.bracket hy ht i j hij v)).trans (add_zero _)
  intro i j hij v
  obtain ⟨n,hn⟩ := h.pair.finite (U i j v)
  change h.pair.value 0 (U i j v) = _
  rw [h.pair.truncate 0 hn]
  apply sum_eq_zero
  intro k _
  rw [zero_add,Pair.coeff,LinearMap.smul_apply]
  exact (congrArg ((factor h.pair.r k : ℂ) • ·) ((ha k).iterate hb k i j hij v)).trans
    (smul_zero _)

end Frame
end Transposition
end Upq.Angular
end
