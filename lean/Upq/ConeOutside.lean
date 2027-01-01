import Upq.ConeMiddle

/-! # The equations outside the final unitary factor -/

noncomputable section
open ClassicalFPP Equiv Module
namespace Upq.Angular.Cone
open Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M : Representations.{0} G.pair}
    {γ : Weight n} {ν μ : Fin n → ℝ} {σ : Perm (Fin n)} {a : Axes p n} {i : Fin n}
    {B : Metric M.V} {f g : M.V →ₗ[ℂ] ℂ} {u : ℕ → ℕ → ℂ}

open Transposition.Frame

variable {x y : AllSlots n (p-n)}

theorem common_before {h : ℕ} {x y : AllSlots n h}
    (hc : Common (joined σ) x y) : x ≠ y ∧ Isotropic.level σ x ≤ Isotropic.level σ y := by
  constructor
  · rintro rfl
    exact hc.elim (lt_irrefl _) (fun h ↦ h.2.2 rfl)
  unfold Common joined at hc
  split_ifs at hc <;> omega

theorem common_after {h : ℕ} {x y : AllSlots n h} (hne : x ≠ y)
    (hle : Isotropic.level σ x ≤ Isotropic.level σ y) : Common (joined σ) x y ∨
    joined σ x = 2*n+1 ∧ joined σ y = 2*n+1 := by
  unfold Common joined
  split_ifs
  · rcases hle.eq_or_lt with e|e
    · exact Or.inl (Or.inr ⟨by omega,by omega,hne⟩)
    exact Or.inl (Or.inl (by omega))
  · exact Or.inl (Or.inl (by omega))
  · exact Or.inl (Or.inl (by omega))
  exact Or.inr ⟨rfl,rfl⟩

theorem inside {h : ℕ} {x : AllSlots n h} (hi : (σ.symm i).val + 1 = n)
    (hx : joined σ x = 2*n+1) : x = pos i ∨ x = neg i ∨ ∃ k, x = rest k := by
  rcases x with (j|j)|j
  · left
    have he : σ.symm j = σ.symm i := by
      apply Fin.ext; unfold joined at hx; split_ifs at hx <;> simp only [Isotropic.level] at * <;> omega
    rw [σ.symm.injective he]
  · right; left
    have he : σ.symm j = σ.symm i := by
      apply Fin.ext; unfold joined at hx; split_ifs at hx <;> simp only [Isotropic.level] at * <;> omega
    rw [σ.symm.injective he]
  exact Or.inr (Or.inr ⟨j,rfl⟩)

namespace Scales
variable (hg : Scales (block M a i) f u g) (hb : CompactAction (block M a i) B)
  (hi : (σ.symm i).val + 1 = n)
include hg hb hi

/-- The annihilator of the functionals satisfying a family of common
equations is invariant under the compact block. -/
private theorem transport (P : (M.V →ₗ[ℂ] ℂ) → Prop) (hf : P f)
    (step : ∀ q, P q → ∀ x y, joined σ x = 2*n+1 → joined σ y = 2*n+1 →
      P (q.comp (Axial.units a G M x y))) (v : M.V)
    (hv : ∀ q, P q → q v = 0) : g v = 0 := by
  let S : Submodule ℂ M.V := ⨅ q, ⨅ _ : P q, LinearMap.ker q
  have mem (x : M.V) : x ∈ S ↔ ∀ q, P q → q x = 0 := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker]
  have hs : Stable (block M a i) S := by
    refine stable_block hi ?_
    intro x y hx hy w hw
    rw [mem]
    exact fun q hq ↦ (mem w).mp hw _ (step q hq x y hx hy)
  exact hg.kills hb hs (fun x hx ↦ (mem x).mp hx f hf) v ((mem v).mpr hv)

theorem outside_off (hc : Transposition.Frame.Character (Isotropic.level σ) (lineWeight (p-n) σ γ ν) (Axial.units a G M) f)
    (h : Common (joined σ) x y) (v : M.V) : g (Axial.units a G M x y v) = 0 := by
  refine hg.transport hb hi (Kills (joined σ) (Axial.units a G M))
    (fun j k hj ↦ hc.off _ _ (common_before hj).1 (common_before hj).2)
    (fun q hq j k hj hk ↦ hq.step (Axial.bracket a G M) (hj.trans hk.symm) (by omega)) _
    (fun q hq ↦ hq x y h v)

theorem outside_diag (hc : Transposition.Frame.Character (Isotropic.level σ) (lineWeight (p-n) σ γ ν) (Axial.units a G M) f)
    (h : joined σ x ≠ 2*n+1) (v : M.V) :
    g (Axial.units a G M x x v) = lineWeight (p-n) σ γ ν x * g v := by
  let c := lineWeight (p-n) σ γ ν x
  let A := Axial.units a G M
  suffices g (A x x v - c • v) = 0 by
    rw [map_sub,map_smul,smul_eq_mul] at this
    exact sub_eq_zero.mp this
  refine hg.transport hb hi (fun q ↦ ∀ w, q (A x x w) = c * q w) (hc.diagonal x) ?_ _
    (fun q hq ↦ by rw [map_sub,map_smul,smul_eq_mul,hq,sub_self])
  intro q hq j k hj hk w
  have h₁ : k ≠ x := fun he ↦ h (he ▸ hk)
  have h₂ : j ≠ x := fun he ↦ h (he ▸ hj)
  have e : A j k (A x x w) = A x x (A j k w) := by
    apply sub_eq_zero.mp
    unfold A
    rw [Axial.bracket a G M j k x x w,if_neg h₁,if_neg h₂,sub_zero]
  change q (A j k (A x x w)) = c * q (A j k w)
  rw [e,hq]

end Scales
end Upq.Angular.Cone
end
