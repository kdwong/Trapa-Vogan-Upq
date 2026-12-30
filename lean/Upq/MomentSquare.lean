import Upq.MomentCoverage
import Upq.InsertedSquare

/-! # The degree-one Gram form from the endpoint moments -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {S : Submodule ℂ V} {T : Submodule ℂ W} {H K B C D : Module.End ℂ V}
    {J Q : Module.End ℂ W} {F : V →ₗ[ℂ] W} {m : ℝ}
namespace MomentExtension
variable (h : MomentExtension S T H K B D J Q F)
include h

variable (hH : SymmetricOn S H) (hJ : SymmetricOn T J)
    (hB : Compatible S H B) (hb : ∀ q ∈ S, B q ∈ S)
    (hD : ∀ q ∈ S, D q = B q - (m:ℂ) • q)
    (hF : ∀ p ∈ S, square J (F p) = square (H*K) p + square H (K p))
include hH hJ hB hb hD hF

theorem value {q : V} {r : W} (he : matched S K D Q F q r) {p : V} (hp : p ∈ S) :
    square J (F p - r) = insertedSquare H K B m p q := by
  obtain ⟨hq,hr⟩ := h.mem he
  have hh : square J r = square H (B q) - m*square (H*B) q := by
    change (⟪J r,r⟫_ℂ).re = (⟪H (B q),B q⟫_ℂ).re - m*(⟪H (B q),q⟫_ℂ).re
    rw [h.pair_powers he he,hD _ hq,map_sub,map_smul,map_sub,map_smul,
      inner_sub_left,inner_smul_left,Complex.conj_ofReal,hB _ (hb _ hq) _ hq,Complex.sub_re,
      Complex.re_ofReal_mul]
  have hc : pairRe J r (F p) = pairRe H (K p) (B q) := by
    rw [hH.real (h.stableK _ hp) (hb _ hq),pairRe,pairRe,h.pair_ground he hp]
  rw [hJ.sub (h.stableF _ hp) hr,hF _ hp,hh,hc,insertedSquare,hH.sub (hb _ hq) (h.stableK _ hp)]
  ring

theorem criterion (hK : SymmetricOn S (H*K)) (hB' : SymmetricOn S (H*B))
    (hC : ∀ q ∈ S, C q = B q - (m:ℂ) • (q + K q)) (hm : 0 ≤ m)
    (hpos : ∀ p ∈ S, 0 ≤ square H p) (hkpos : ∀ p ∈ S, 0 ≤ square (H*K) p)
    (hbpos : ∀ p ∈ S, 0 ≤ square (H*B) p) (hs : ∀ p ∈ S, ∃ q ∈ S, B q = p) :
    (∀ w ∈ T, 0 ≤ square J w) ↔ (∀ p ∈ S, 0 ≤ square (H*C) p) := by
  constructor
  · intro ht p hp
    obtain ⟨q,hq,he⟩ := hs _ (S.add_mem hp (h.stableK _ hp))
    obtain ⟨r,hr⟩ := h.exists_match hq
    rw [inserted_backward hB' hC hp hq he,← h.value hH hJ hB hb hD hF hr hp]
    exact add_nonneg (hbpos _ (S.sub_mem hp (S.smul_mem _ hq)))
      (mul_nonneg hm (ht _ (T.sub_mem (h.stableF _ hp) (h.mem hr).2)))
  · intro hc v hv
    obtain ⟨p,hp,q,r,hr,rfl⟩ := h.cover hv
    have hq := (h.mem hr).1
    rw [h.value hH hJ hB hb hD hF hr hp,inserted_forward hH hK hC hp hq (h.stableK _ hp) (hb _ hq)]
    exact add_nonneg (add_nonneg (hkpos _ (S.sub_mem hp (S.smul_mem _ hq)))
      (hpos _ (S.sub_mem (S.sub_mem (hb _ hq) (h.stableK _ hp)) (S.smul_mem _ hq))))
      (mul_nonneg hm (hc _ hq))

end MomentExtension
end Upq.Hermitian
