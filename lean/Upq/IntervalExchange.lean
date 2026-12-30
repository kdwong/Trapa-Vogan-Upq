import Upq.RestrictedWord
import Upq.SpectralRestriction
import Upq.CompactRoots
import Upq.HighestExchange

/-! # Internal and cross exchanges on the highest face -/

noncomputable section
open LinearMap
namespace Upq.Angular.Sides
variable {n a b : ℕ} {S : Sides n a b} {A : Order n} {L : Space a} {N : Space b}
    {U : Space n} {p : L.V} {q : N.V} {v : U.V}

theorem exchange_left (hu : U.Rational) (hl : L.Rational) (f : L.V →ₗ[ℂ] U.V)
    (hf : ∀ i j z, U.E (S.left i) (S.left j) (f z) = -f (L.E j i z))
    (hwt : ∀ z ∈ L.weight (S.L A).γ, f z ∈ U.weight A.γ)
    (hp : p ∈ L.weight (S.L A).γ) (i j) (t : ℝ) :
    U.exchange A.γ (S.left i) (S.left j) t (f p) =
      f (L.exchange (S.L A).γ i j t p) := by
  have hd : Space.diff (S.L A).γ i j = Space.diff A.γ (S.left i) (S.left j) := by
    rw [Space.diff,Space.diff,Lγ,Lγ,show -A.γ (S.left i) - -A.γ (S.left j) =
      -(A.γ (S.left i) - A.γ (S.left j)) by omega,Int.natAbs_neg]
  unfold Space.exchange
  rw [hd]
  refine Hermitian.spectral_on _ _ _ (fun _ hz ↦ hl.casimir_stable i j hz) f ?_ hp
  intro z hz
  change U.casimir _ _ _ (f z) = f (L.casimir _ _ _ z)
  rcases le_total (A.γ (S.left i)) (A.γ (S.left j)) with e|e
  · have he : (S.L A).γ j ≤ (S.L A).γ i := by simpa using e
    rw [hu.casimir_of_ge e (hwt z hz),hl.casimir_of_le he,Module.End.mul_apply,hf,map_neg,hf,neg_neg]
  · have he : (S.L A).γ i ≤ (S.L A).γ j := by simpa using e
    rw [hu.casimir_of_le e,hl.casimir_of_ge he hz,Module.End.mul_apply,hf,map_neg,hf,neg_neg]

theorem exchange_right (hu : U.Rational) (hn : N.Rational) (g : N.V →ₗ[ℂ] U.V)
    (hg : ∀ i j z, U.E (S.right i) (S.right j) (g z) = g (N.E i j z))
    (q : N.V) (k l) (t : ℝ) :
    U.exchange A.γ (S.right k) (S.right l) t (g q) =
      g (N.exchange (S.R A).γ k l t q) := by
  unfold Space.exchange
  rw [Space.diff,Space.diff,S.Rγ,S.Rγ]
  apply Hermitian.spectral_map
  intro z
  change U.casimir A.γ (S.right k) (S.right l) (g z) =
    g (N.casimir (S.R A).γ k l z)
  by_cases e : A.γ (S.right l) ≤ A.γ (S.right k)
  · have e' : (S.R A).γ l ≤ (S.R A).γ k := e
    rw [hu.casimir_of_le e,hn.casimir_of_le e',Module.End.mul_apply,Module.End.mul_apply,hg,hg]
  · have e' : ¬(S.R A).γ l ≤ (S.R A).γ k := e
    rw [Space.casimir,Space.casimir,Space.raise,Space.raise,if_neg e,if_neg e',
      hu.adjoint,hn.adjoint,Module.End.mul_apply,Module.End.mul_apply,hg,hg]

theorem cross_fixed (hu : U.Rational) (ha : Antitone A.γ) (hv : v ∈ U.weight A.γ)
    (i k) (h : U.E (S.left i) (S.right k) v = 0) (t : ℝ) :
    U.exchange A.γ (S.left i) (S.right k) t v = v ∧
      U.exchange A.γ (S.right k) (S.left i) t v = v := by
  have he := ha (S.left_right i k).le
  constructor
  · apply U.exchange_fixed
    rw [Space.raise,if_pos he,h]
  · have hz : U.casimir A.γ (S.right k) (S.left i) v = 0 := by
      rw [hu.casimir_of_ge he hv,h,map_zero]
    simpa using U.exchange_apply A.γ (S.right k) (S.left i) 0 t v (by simp [level,hz])

end Upq.Angular.Sides
