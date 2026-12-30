import Upq.ThetaStage

/-! # Multiplicity, degree and norm of the minimal type -/

noncomputable section
open ClassicalFPP
namespace Upq.ThetaStage

variable {r s : ℕ} {D : Datum} {a b : ℤ} (L : ThetaStage D a b r s)
variable {S : Finset (Index D.p D.q)} {Q : Shape D.p D.q}

theorem vec_mem (h : L.Spectrum) (x : D.Source a b Q) :
    L.vector Q x ∈ L.G.hw L.T (Q.target r s) := by
  rw [← h.image]
  exact ⟨x,rfl⟩

theorem vec_onto (h : L.Spectrum) {x : L.T.V} (hx : x ∈ L.G.hw L.T (Q.target r s)) :
    ∃ v, L.vector Q v = x := by
  rw [← h.image] at hx
  exact hx

theorem minimal_degree (h : L.Correspondence) (hc : D.Cut S)
    (hs : Separates D.τ.val S a b) (Y : L.G.SimpleQuotient L.T) :
    L.G.Occurs Y.Y (liftType r s a b D.τ) :=
  h.howe Y _ D.lowest.1 (D.least_degree hc hs)

theorem lifted_line (h : L.Spectrum) (hc : D.Cut S) (hs : Separates D.τ.val S a b)
    (ho : L.G.Occurs L.T (liftType r s a b D.τ)) :
    Module.finrank ℂ (L.G.hw L.T (liftType r s a b D.τ)) = 1 := by
  let R := Shape.ofWeight a b D.τ
  obtain ⟨v,hv,hv0⟩ := (L.G.occurs_iff_highest _ h.hc _).mp ho
  obtain ⟨x,rfl⟩ := L.vec_onto (Q := R) h hv
  have hx : x ≠ 0 := by intro hz; simp [hz] at hv0
  let z : L.G.hw L.T (liftType r s a b D.τ) := ⟨_,hv⟩
  have hz : z ≠ 0 := fun he ↦ hv0 (congrArg Subtype.val he)
  apply (finrank_eq_one_iff_of_nonzero' z hz).mpr
  rintro ⟨w,hw⟩
  obtain ⟨y,rfl⟩ := L.vec_onto (Q := R) h hw
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp (D.source_line hc hs) y
  refine ⟨star c, Subtype.ext ?_⟩
  change star c • L.vector R x = L.vector R (c • x)
  rw [map_smulₛₗ, starRingEnd_apply]

theorem type_support (h : L.Spectrum) (η : Dominant r s) (ho : L.G.Occurs L.T η) :
    ∃ Q : Shape D.p D.q, η = Q.target r s ∧ (D.support a b Q).Nonempty := by
  obtain ⟨Q,rfl⟩ := h.cover η ho
  obtain ⟨v,hv,hv0⟩ := (L.G.occurs_iff_highest _ h.hc _).mp ho
  obtain ⟨x,rfl⟩ := L.vec_onto (Q := Q) h hv
  exact ⟨Q,rfl,D.support_of_vector a b (Q := Q) (v := x)
    (by intro h0; simp [h0] at hv0)⟩

theorem lowest (h : L.Spectrum) (hc : D.Cut S) (hsep : Separates D.τ.val S a b)
    (hr : 3*(D.p+D.q) ≤ r) (hs : 3*(D.p+D.q) ≤ s) (hd : (r : ℤ)-s = a-b)
    (Y : L.G.SimpleQuotient L.T) (ho : L.G.Occurs Y.Y (liftType r s a b D.τ)) :
    L.G.Lowest Y.Y (liftType r s a b D.τ) := by
  refine ⟨ho, ?_⟩
  intro η hη
  obtain ⟨Q,rfl,μ,hμ⟩ := L.type_support h η (Y.occurs h.hc hη)
  exact D.lifted_norm_le hc hsep hr hs hd μ hμ.1 _ Q.fits
    (Q.inside_of_mult D.G a b hμ.2).contained

end Upq.ThetaStage
