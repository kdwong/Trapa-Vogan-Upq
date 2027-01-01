import Upq.Aq.CompactDirection

/-! # Degree of the compact type on the bottom layer -/

noncomputable section
open ClassicalFPP ClassicalFPP.LieCochain Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Parabolic
open Rows
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 250000
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q} (P : Parabolic G J)
  {Z : Representations.{0} P.pair} {c : ℂ}
local notation "𝓘" => Fin (p+q)
local notation "V" => (P.N.normalizedCoinductionFunctor.obj Z)

theorem grading_central (x : P.levi) : ⁅P.centralLevi slope,x⁆ = 0 := by
  apply Subtype.ext
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie ⁅(P.centralUpper slope).val,x.val⁆ = G.coords.lie 0
  rw [G.coords.lie.map_lie,P.central_matrix,LieRing.of_associative_ring_bracket,map_zero]
  ext i j
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,Matrix.zero_apply]
  by_cases h : P.layout.block i = P.layout.block j
  · simp only [weights,h,mul_comm,sub_self]
  rw [(P.levi_entries _).mp x.property i j h,mul_zero,zero_mul,sub_self]

theorem grading_scalar (hi : Z.IsIrreducible) {v : Z.V} (hv : v ≠ 0)
    (he : P.normalized Z (P.centralLevi slope) v = c • v) (w : Z.V) :
    P.normalized Z (P.centralLevi slope) w = c • w := by
  let := Z.coaction
  let E := (P.normalized Z (P.centralLevi slope)).eigenspace c
  have hs (x : P.levi) (u : Z.V) (hu : u ∈ E) : Z.action x u ∈ E := by
    have h : P.normalized Z x u ∈ E := by
      have h₁ := congrArg (P.normalized Z) (P.grading_central x)
      rw [LieHom.map_lie,map_zero,LieRing.of_associative_ring_bracket,sub_eq_zero] at h₁
      apply Module.End.mem_eigenspace_iff.mpr
      refine (DFunLike.congr_fun h₁ u).trans ?_
      change P.normalized Z x (P.normalized Z (P.centralLevi slope) u) = _
      rw [Module.End.mem_eigenspace_iff.mp hu,map_smul]
    rw [P.normalized_apply] at h
    exact (E.add_mem_iff_left (E.smul_mem _ hu)).mp h
  let S := (show ConnectedPair P.pair from P.realized.connected).stable Z E hs
  rcases hi.2 S.carrier S.stable with h|h
  · have hm : v ∈ S.carrier := (show v ∈ E from Module.End.mem_eigenspace_iff.mpr he)
    rw [h,TauCeti.Subcomodule.mem_bot] at hm
    exact (hv hm).elim
  have ht : E = ⊤ := TauCeti.Subcomodule.toSubmodule_eq_top.mpr h
  exact Module.End.mem_eigenspace_iff.mp (show w ∈ E by rw [ht]; trivial)

theorem central_bound (hi : Z.IsIrreducible) {v : Z.V} (hv : v ≠ 0)
    (he : P.normalized Z (P.centralLevi slope) v =
      (P.compactTrace (P.weights slope) + c) • v)
    (w : ℂ) (y : (V).V)
    (hy : (V).action (P.centralUpper slope).val y = w • y) (hn : y ≠ 0) :
    c.re + (∑ i, max 0 (P.compactDiff i).re) ≤ w.re := by
  have ht (x : Z.V) : (P.N.normalizedInflationFunctor.obj Z).action (P.centralUpper slope) x =
      (P.compactTrace (P.weights slope) + c) • x := P.grading_scalar hi hv he x
  obtain ⟨l,hl,_⟩ := coinduced_weight P.N.parabolic (P.N.normalizedInflationFunctor.obj Z)
    P.N.ambient_bracket P.isCompl.symm P.oppositeBasis (P.delta slope) (P.centralUpper slope)
    (P.delta_action slope) _ ht w y hy hn
  rw [hl,Complex.sub_re,Complex.add_re,P.compactDiff_sum]
  rw [add_comm c.re]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (weight_sum_nonpos (d := P.delta slope) (P.delta_le slope slope_anti) l))

/-- In the extremal case each compact root in the nilradical must
occur in the cochain and none of its opposites can occur. -/
theorem central_degree (W : Representations.{0} P.N.ambientPair)
    (hb : ∀ (w : ℂ) (y : W.V), W.action (P.centralUpper slope).val y = w • y → y ≠ 0 →
      c.re + (∑ i, max 0 (P.compactDiff i).re) ≤ w.re)
    (T : Representations.{0} (Rows.pair G))
    (hT : GradeBound (T.action (P.central slope).val) c.re) (j : ℕ)
    (h : CompactRelative.Admits P.compactAtLevi P.compactLevi
      (Representations.restrictCompact P.compactRestriction T)
      (P.N.stage.restrictAmbientToCompact.obj W) j) : j = P.N.degree := by
  obtain ⟨f,hf,ha⟩ := h
  rw [← P.compactDiff_card]
  refine ExteriorWeight.forced_degree (B := quotientAdjointLieHom P.compactLevi (P.central slope))
    (Matrix.stdBasis ℂ (𝓘) (𝓘)) P.compactQuotient P.compactDiff P.compactDiff_weight
    P.compactQuotient_onto P.compactDiff_killed j f hf hT
    (W.action (P.centralUpper slope).val) (ha (P.central slope)) hb

end Upq.Aq.Parabolic
end
