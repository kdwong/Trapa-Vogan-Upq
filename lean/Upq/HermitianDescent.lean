import Upq.TraceScalar

/-! # The normalized pairing on the irreducible quotient -/

noncomputable section
open ClassicalFPP
open scoped ComplexConjugate
namespace Upq.UnitaryPair
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {B : Sesqui T.V} {L : Space n} {μ : Dominant p n}

theorem Invariant.half_trace (hb : G.Invariant T B) (S : L.V →ₗ[ℂ] T.V)
    (hr : (tracePair L B S S).im = 0) :
    tracePair L (hb.part (1/2)).toForm S S = tracePair L B S S := by
  have he : conj (tracePair L B S S) = tracePair L B S S := Complex.conj_eq_iff_im.mpr hr
  have hm : tracePair L (hb.part (1/2)).toForm S S =
      1/2 * tracePair L B S S + 1/2 * conj (tracePair L B S S) := by
    simp only [tracePair_apply,part_apply,map_div₀,map_one,map_ofNat,map_sum,
      Finset.mul_sum,Finset.sum_add_distrib]
  rw [hm,he]
  ring

theorem SimpleQuotient.normalized (Y : G.SimpleQuotient T)
    (hc : T.IsHarishChandra) (hs : ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y μ)
    (hl : Module.finrank ℂ (G.hw T μ) = 1) (hb : G.Invariant T B)
    (L : Space n) (S : L.V →ₗ[ℂ] T.V) (hp : 0 < (tracePair L B S S).re)
    (hr : (tracePair L B S S).im = 0) :
    ∃ H : G.Form Y.Y, H.toForm.Nondegenerate ∧
      ∀ x y, B x y = H.toForm (Y.map x) (Y.map y) := by
  obtain ⟨H,hh⟩ := Y.descend (hb.part (1/2)) (Y.kernel_in_radical hc _ hs hl)
  have he : tracePair L H.toForm (Y.map.comp S) (Y.map.comp S) = tracePair L B S S := by
    rw [← hb.half_trace S hr]
    simp only [tracePair_apply,LinearMap.comp_apply,hh]
  have ht : tracePair L B S S ≠ 0 := by
    intro e
    rw [e,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  have hn : H.toForm ≠ 0 := by
    intro e
    apply ht
    rw [← he,e]
    simp [tracePair_apply]
  obtain ⟨c,hc'⟩ := Y.scalar hc hs hl H hn hb
  have ht' := trace_scalar hc' S S
  rw [he] at ht'
  have eq : c = 1 := mul_right_cancel₀ ht (ht'.symm.trans (one_mul _).symm)
  exact ⟨H,Representations.InvariantHermitianForm.pair_nondegenerate_of_irreducible
    G.points G.separate G.real H Y.simple hn,fun x y ↦ by rw [hc',eq,one_mul]⟩

end Upq.UnitaryPair
