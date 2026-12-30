import Upq.MultiplicityTrace
import Upq.PairingScalar

/-! # Fixing the scalar by one positive trace -/

noncomputable section
open ClassicalFPP
namespace Upq
open Angular
variable {p n : ℕ} {L : Space n} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {B : Sesqui V} {H : Sesqui W} {c : ℂ}

theorem trace_scalar {q : V →ₗ[ℂ] W} (he : ∀ x y, B x y = c * H (q x) (q y))
    (S T : L.V →ₗ[ℂ] V) :
    tracePair L B S T = c * tracePair L H (q.comp S) (q.comp T) := by
  simp only [tracePair_apply,he,LinearMap.comp_apply,Finset.mul_sum]

theorem trace_real (h : H.IsSymm) (T : L.V →ₗ[ℂ] W) : (tracePair L H T T).im = 0 := by
  exact Complex.conj_eq_iff_im.mp ((tracePair_symm L h).eq T T)

theorem scalar_pos {x y : ℂ} (he : x = c * y) (hx : x.im = 0) (hx' : 0 < x.re)
    (hy : y.im = 0) (hy' : 0 ≤ y.re) : ∃ r : ℝ, 0 < r ∧ c = r := by
  rw [he,Complex.mul_re,hy,mul_zero,sub_zero] at hx'
  rw [he,Complex.mul_im,hy,mul_zero,zero_add] at hx
  have ha := pos_of_mul_pos_left hx' hy'
  have hb := pos_of_mul_pos_right hx' ha.le
  have hc := (mul_eq_zero.mp hx).resolve_right hb.ne'
  exact ⟨c.re,ha,Complex.ext rfl hc⟩

namespace UnitaryPair.SimpleQuotient
variable {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {δ : Angular.Weight n} (Y : G.SimpleQuotient T)

theorem positive_scalar (hc : T.IsHarishChandra) (hL : L.Simple δ)
    (hs : ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y (dominantLower p hL.dominant))
    (hl : Module.finrank ℂ (G.hw T (dominantLower p hL.dominant)) = 1)
    (H : G.Form Y.Y) (hn : G.PositiveAt Y.Y H (dominantLower p hL.dominant))
    {B : Sesqui T.V} (hb : G.Invariant T B)
    (S : L.V →ₗ[ℂ] T.V) (hS : LowerMap L (G.units T) S)
    (hp : 0 < (tracePair L B S S).re) (hr : (tracePair L B S S).im = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, B x y = (r : ℂ) * H.toForm (Y.map x) (Y.map y) := by
  obtain ⟨c,he⟩ := Y.scalar hc hs hl H (G.form_ne_zero _ H (hs Y) hn) hb
  have ht := (G.trace_iff Y.Y Y.hc H hL).mpr hn.nonnegative _ (hS.comp Y.intertwines)
  obtain ⟨r,hr,rfl⟩ := scalar_pos (trace_scalar he S S) hr hp (trace_real H.hermitian _) ht
  exact ⟨r,hr,he⟩

end UnitaryPair.SimpleQuotient
end Upq
