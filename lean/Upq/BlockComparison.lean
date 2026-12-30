import Upq.BlockKernel
import Upq.MatchedPowers
import Upq.PowersPairing

/-! # Comparing the two-block equation with a second Hermitian space -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {H K P : Module.End ℂ V} {S : Submodule ℂ V} {a c s : ℝ}
variable {T : Submodule ℂ W} {B Q : Module.End ℂ W} {F : V →ₗ[ℂ] W}

def initialPair (K : Module.End ℂ V) (x : V) : V × V := (x,-K x)

def differenceMap (H K : Module.End ℂ V) : V × V →ₗ[ℂ] V :=
  (H.comp K).comp (LinearMap.fst ℂ V V) - (H.comp K).comp (LinearMap.snd ℂ V V)

theorem differenceMap_apply (H K : Module.End ℂ V) (p q : V) :
    differenceMap H K (p,q) = H (K p) - H (K q) := rfl

structure BlockComparison (S : Submodule ℂ V) (T : Submodule ℂ W)
    (H K P : Module.End ℂ V) (B Q : Module.End ℂ W) (F : V →ₗ[ℂ] W) (a c : ℝ) : Prop where
  posA : 0 < a
  posC : 0 < c
  stableH : ∀ x ∈ S, H x ∈ S
  stableK : ∀ x ∈ S, K x ∈ S
  stableP : ∀ x ∈ S, P x ∈ S
  stableQ : ∀ w ∈ T, Q w ∈ T
  stableF : ∀ x ∈ S, F x ∈ T
  comm : ∀ x, H (K x) = K (H x)
  moments : ∀ x ∈ S, ∀ y ∈ S, ∀ m : ℕ,
    ⟪differenceMap H K ((blocks P K a c ^ m) (initialPair K x)),y⟫_ℂ =
      ⟪B ((Q^m) (F x)),F y⟫_ℂ

namespace BlockComparison
variable (h : BlockComparison S T H K P B Q F a c)
include h

theorem stable (x : V) (hx : x ∈ S) (m : ℕ) :
    (blocks P K a c ^ m) (initialPair K x) ∈ S.prod S := by
  induction m with
  | zero =>
    rw [pow_zero,Module.End.one_apply]
    exact ⟨hx,S.neg_mem (h.stableK x hx)⟩
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact blocks_stable h.stableP h.stableK _ _ _ ih

theorem solve [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hs : 0 < s)
    (hj : ∀ x ∈ S, H (K x) = 0 → H (P x + (s:ℂ) • x) = 0 → H x = 0)
    (hw : ∀ w ∈ T, B (Q w + (s:ℂ) • w) = 0 → B w = 0)
    (x : V) (hx : x ∈ S) :
    ∃ q ∈ S, H (eliminated P K a c s q) = -((a:ℂ)*c+s+c) • H (K x) := by
  let f : S → V × V := fun i ↦ initialPair K i.val
  let g : S → W := fun i ↦ F i.val
  let φ : S → (V × V →ₗ[ℂ] ℂ) := fun j ↦ (innerₛₗ ℂ j.val).comp (differenceMap H K)
  let ψ : S → W →ₗ[ℂ] ℂ := fun j ↦ (innerₛₗ ℂ (F j.val)).comp B
  have he (i j : S) (m : ℕ) :
      φ j ((blocks P K a c ^ m) (f i)) = ψ j ((Q^m) (g i)) := by
    have hh := congrArg (starRingEnd ℂ) (h.moments _ i.property _ j.property m)
    rw [inner_conj_symm,inner_conj_symm] at hh
    exact hh
  have hk (v : V × V) (hv : v ∈ S.prod S) (w : W) (ht : w ∈ T)
      (he' : ∀ j, φ j v = ψ j w)
      (hz : H.prodMap H (blocks P K a c v + (s:ℂ) • v) = 0)
      (hz' : B (Q w + (s:ℂ) • w) = 0) : H.prodMap H v = 0 ∧ B w = 0 := by
    have hb := hw w ht hz'
    have hd : differenceMap H K v ∈ S :=
      S.sub_mem (h.stableH _ (h.stableK _ hv.1)) (h.stableH _ (h.stableK _ hv.2))
    have hd' : differenceMap H K v = 0 := by
      have hh : ⟪differenceMap H K v,differenceMap H K v⟫_ℂ =
          ⟪F (differenceMap H K v),B w⟫_ℂ := he' ⟨_,hd⟩
      rw [hb,inner_zero_right] at hh
      exact inner_self_eq_zero.mp hh
    exact ⟨blocks_kernel h.posA h.posC hs h.comm hj hv.2 (sub_eq_zero.mp hd') hz,hb⟩
  obtain ⟨v,hv,hv'⟩ := matched_powers f g φ ψ (fun i ↦ h.stable _ i.property)
    (fun i ↦ powers_mem h.stableQ (h.stableF _ i.property)) he hk ⟨x,hx⟩
  exact ⟨v.2,hv.2,eliminate_solution h.comm hv'⟩

end BlockComparison
end Upq.Hermitian
