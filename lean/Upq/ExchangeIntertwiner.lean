import Upq.ExchangeRootPair
import Upq.ExchangeEvaluation

/-! # The adjacent intertwining operator for arbitrary real principal series -/

noncomputable section
open ClassicalFPP Equiv Module
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Transposition Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M N : Representations.{0} G.pair}
  {γ : Weight n} {ν : Fin n → ℝ} {σ τ : Perm (Fin n)} {i j : Fin n}
open CategoryTheory Representations
namespace Angular.Transposition

theorem string_swap {L : Space n} (h : L.Rational) {l : ℕ} {v : L.V}
    (hx : L.String γ i j l v) : L.String γ j i l v := by
  have hd : Space.diff γ j i = Space.diff γ i j := by
    unfold Space.diff
    rw [← neg_sub (γ i) (γ j),Int.natAbs_neg]
  refine ⟨hx.1,?_⟩
  rw [hd,← hx.2]
  rcases le_total (γ j) (γ i) with e|e
  · rw [h.casimir_of_ge e hx.1,h.casimir_of_le e,End.mul_apply]
  rw [h.casimir_of_ge e hx.1,h.casimir_of_le e,End.mul_apply]

def OnStrings (F : G.Flag M γ ν σ) (H : G.Flag N γ ν τ)
    (i j : Fin n) (t : ℝ) (φ : M ⟶ N) : Prop :=
  ∀ (L : Space n), L.Rational → ∀ (B : L.V →ₗ[ℂ] M.V), LowerMap L (G.units M) B →
    ∀ x, (∀ v, F.ev (B v) = ⟪x,v⟫_ℂ) → ∀ l, L.String γ i j l x → ∀ v,
      H.ev (linearMap φ (B v)) = (scalar (Space.diff γ i j) l t : ℂ) * F.ev (B v)

variable {F : G.Flag M γ ν σ} {H : G.Flag N γ ν τ} {t : ℝ} {φ : M ⟶ N}

theorem OnStrings.swap (h : OnStrings F H i j t φ) : OnStrings F H j i t φ := by
  intro L hL B hB x hx l hl v
  have hd : Space.diff γ j i = Space.diff γ i j := by
    unfold Space.diff
    rw [← neg_sub (γ i) (γ j),Int.natAbs_neg]
  rw [hd]
  exact h L hL B hB x hx l (string_swap hL hl) v

private theorem construct (F : G.Flag M γ ν σ) (S : Frame (AllSlots n (p-n)))
    (hs : S.Swap (Isotropic.level σ) (Isotropic.level τ))
    (hn : i ≠ j) (hγ : γ j ≤ γ i) (ht : 0 ≤ t)
    (hroot : S.up (Axial.units F.a G M) = compactRoot F.a G M i j ∧
      S.down (Axial.units F.a G M) = compactRoot F.a G M j i)
    (hr : lineWeight (p-n) σ γ ν S.a - lineWeight (p-n) σ γ ν S.b =
      ((t + Space.diff γ i j / 2 + 1 : ℝ) : ℂ)) :
    (∀ {N : Representations.{0} G.pair} (H : G.Flag N γ ν τ), F.a = H.a →
      ∃ φ : M ⟶ N, OnStrings F H i j t φ) ∧
    ((∀ l, scalar (Space.diff γ i j) l t ≠ 0) → Nonempty (G.Flag M γ ν τ)) := by
  have hc := character F
  have hh : S.Highest (Axial.units F.a G M) F.ev (t + Space.diff γ i j / 2 + 1) := by
    refine ⟨Axial.bracket _ _ _,?_,by positivity,
      hc.off S.a S.b S.ab (by have := hs.ab; omega),
      hc.off S.d S.c S.cd.symm (by have := hs.dc; omega),?_⟩
    · rw [hroot.1]; exact compact_finite F.a G M hn
    · intro v
      rw [map_sub,hc.diagonal,hc.diagonal,← sub_mul,hr]
  have hm := hh.exchange hs hc (line_change F.a σ τ γ ν)
  refine ⟨?_,?_⟩
  · intro N H ha
    have hm' : Frame.Character (Isotropic.level τ) (lineWeight (p-n) τ γ ν)
        (Axial.units H.a G M) (hh.pair.series 0) := by rw [← ha]; exact hm
    obtain ⟨φ,hφ⟩ := map_of_character H hm'
    refine ⟨φ,?_⟩
    intro L hL B hB x hx l hl v
    rw [show H.ev (linearMap φ (B v)) = hh.pair.series 0 (B v) from DFunLike.congr_fun hφ _]
    refine hh.pair.evaluate ht hL hn hγ hl rfl hh.down_commutes hh.down_eval ?_ ?_ hx v
    · intro w
      change S.up (Axial.units F.a G M) _ = _
      rw [hroot.1,lower _ hB]
    intro w
    rw [hroot.2,lower _ hB]
  intro hreg
  have hcov := character_iff.mpr hm
  refine ⟨⟨F.a,_,F.hc,replace_evaluation F hcov ?_,differential_of_covariant hcov⟩⟩
  intro U hu hz
  have hp := compact_pair F hn hγ
  rw [← hroot.1,← hroot.2] at hp
  refine hh.pair.regular hp ?_ hh.down_commutes hh.down_eval ht rfl hreg hz
  have hs (i j : Fin n) (v) (hv : v ∈ U) : compactRoot F.a G M i j v ∈ U :=
    U.add_mem (hu (Axial.upper F.a i) (Axial.upper F.a j) rfl v hv)
      (hu (.inr i) (.inr j) rfl v hv)
  intro v hv
  change S.down _ (S.up _ v) ∈ _
  rw [hroot.2,hroot.1]
  exact hs j i _ (hs i j _ hv)

/-- Either angular order is possible. The denominator parameter is
one plus the real difference plus half the absolute angular difference. -/
theorem adjacent (ha : F.a = H.a) (h : Adjacent σ τ i j) (ht : ν j ≤ ν i) :
    ∃ φ : M ⟶ N, OnStrings F H i j (ν i-ν j) φ := by
  rcases le_total (γ j) (γ i) with e|e
  · exact (construct F _ (h.swapped _) h.ne e (sub_nonneg.mpr ht) (roots F.a h.ne)
      (h.first F.a e ν)).1 H ha
  obtain ⟨φ,hφ⟩ := (construct F _ (h.swapped _).turn h.ne.symm e (sub_nonneg.mpr ht)
    (turned F.a h.ne) (h.second F.a e ν)).1 H ha
  exact ⟨φ,hφ.swap⟩

/-- At a tie, the transformed evaluation realizes the new order on
the very same Harish–Chandra module. -/
theorem adjacent_equal (F : G.Flag M γ ν σ) (h : Adjacent σ τ i j) (ht : ν i = ν j) :
    Nonempty (G.Flag M γ ν τ) := by
  have hz (a b : Fin n) (l : ℕ) : scalar (Space.diff γ a b) l (ν i-ν j) ≠ 0 := by
    rw [ht,sub_self,scalar_at_zero]
    exact pow_ne_zero _ (by norm_num)
  rcases le_total (γ j) (γ i) with e|e
  · exact (construct F _ (h.swapped _) h.ne e (sub_nonneg.mpr ht.ge)
      (roots F.a h.ne) (h.first F.a e ν)).2 (hz _ _)
  exact (construct F _ (h.swapped _).turn h.ne.symm e (sub_nonneg.mpr ht.ge)
    (turned F.a h.ne) (h.second F.a e ν)).2 (hz _ _)

end Angular.Transposition
end Upq
end
