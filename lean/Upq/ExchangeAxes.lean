import Upq.ExchangeCharacter

/-! # The two orientations of an adjacent pair of isotropic lines -/

noncomputable section
open ClassicalFPP Equiv Module
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Transposition Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M N : Representations.{0} G.pair}
  {γ : Weight n} {ν : Fin n → ℝ} {σ τ : Perm (Fin n)} {i j : Fin n}

namespace Angular.Transposition

def Frame.turn {ι : Type} (S : Frame ι) : Frame ι :=
  ⟨S.d,S.c,S.b,S.a,S.cd.symm,S.bd.symm,S.ad.symm,S.bc.symm,S.ac.symm,S.ab.symm⟩

theorem Frame.Swap.turn {ι : Type} {S : Frame ι} {l m : ι → ℤ} (s : S.Swap l m) :
    S.turn.Swap l m :=
  ⟨s.dc,s.ab,s.separated.symm,s.d,s.c,s.b,s.a,s.unique,
    fun i ha hb hc hd ↦ s.rest i hd hc hb ha⟩

def lines (h : ℕ) (hn : i ≠ j) : Frame (AllSlots n h) :=
  ⟨pos i,pos j,neg i,neg j,by simp [hn],by simp,by simp,by simp,by simp,by simp [hn]⟩

structure Adjacent (σ τ : Perm (Fin n)) (i j : Fin n) : Prop where
  step : (σ.symm i).val + 1 = (σ.symm j).val
  left : τ.symm i = σ.symm j
  right : τ.symm j = σ.symm i
  rest : ∀ k, k ≠ i → k ≠ j → τ.symm k = σ.symm k

namespace Adjacent
variable (h : Adjacent σ τ i j)
include h

theorem ne : i ≠ j := by
  have := h.step
  rintro rfl
  omega

omit h in
private theorem unique {m : ℕ} (x y : AllSlots n m) (he : Isotropic.level τ x = Isotropic.level τ y)
    (hd : Isotropic.level τ x ≠ Isotropic.level σ x ∨ Isotropic.level τ y ≠ Isotropic.level σ y) : x = y := by
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;>
    simp only [Isotropic.level] at he hd <;> (try simp only [Sum.inl.injEq,Sum.inr.injEq]) <;>
    first | omega | (apply τ.symm.injective; apply Fin.ext; omega)

theorem swapped (m : ℕ) : (lines m h.ne).Swap (Isotropic.level σ) (Isotropic.level τ) := by
  have he := h.step
  refine ⟨?_,?_,?_,?_,?_,?_,?_,@unique n σ τ m,?_⟩
  all_goals try solve | simp [lines,Isotropic.level,h.left,h.right] <;> omega
  rintro ((k|k)|k) ha hb hc hd
  all_goals simp only [lines,ne_eq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,not_false_eq_true]
    at ha hb hc hd
  · simp only [Isotropic.level,h.rest k ha hb]
  · simp only [Isotropic.level,h.rest k hc hd]
  rfl

omit h in
private theorem diff_eq (hγ : γ j ≤ γ i) : (Space.diff γ i j : ℝ) = (γ i:ℝ) - γ j := by
  rw [← Int.cast_sub,← Int.natAbs_of_nonneg (sub_nonneg.mpr hγ),Int.cast_natCast]
  rfl

theorem first (a : Axes p n) (hγ : γ j ≤ γ i) (ν : Fin n → ℝ) :
    lineWeight (p-n) σ γ ν (pos i) - lineWeight (p-n) σ γ ν (pos j) =
      ((ν i - ν j + Space.diff γ i j / 2 + 1 : ℝ) : ℂ) := by
  have hs := congrArg (Nat.cast (R := ℝ)) h.step
  rw [lineWeight,lineWeight,Fibre.holomorphic a,Fibre.holomorphic a,← Complex.ofReal_sub,
    diff_eq hγ]
  simp only [Axes.hol,rho,← hs]
  push_cast; ring

theorem second (a : Axes p n) (hγ : γ i ≤ γ j) (ν : Fin n → ℝ) :
    lineWeight (p-n) σ γ ν (neg j) - lineWeight (p-n) σ γ ν (neg i) =
      ((ν i - ν j + Space.diff γ j i / 2 + 1 : ℝ) : ℂ) := by
  have hs := congrArg (Nat.cast (R := ℝ)) h.step
  rw [lineWeight,lineWeight,Fibre.antiholomorphic a,Fibre.antiholomorphic a,← Complex.ofReal_sub,
    diff_eq hγ]
  simp only [Axes.anti,rho,← hs]
  push_cast; ring

end Adjacent
end Angular.Transposition
end Upq
end
