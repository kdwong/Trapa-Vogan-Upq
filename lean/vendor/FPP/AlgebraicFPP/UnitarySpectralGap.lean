import AlgebraicFPP.UnitarySpectralRows

/-! Selection at a gap and estimates for all the other blocks. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
open SpectralPolynomial UnitaryRows
namespace UnitaryBlock

variable {B : UnitaryBlock} {ℓ h : ℝ}

theorem fits_boundary (hb : B.IsValid) {r : Bool} (hf : UnitaryBlockDatum.Fits B r)
    (hx : ∀ i, 1/2 < B.exponent i) :
    ∃ s, (B.spectralBlock r).Boundary s := by
  obtain ⟨he,ha⟩ := B.rowOffset_fits hb hf
  have hr : blockRowSize (!r) B = min B.topSize B.bottomSize := by
    cases r <;> simp [blockRowSize,he]
  have hn := hb.1
  haveI : Nonempty (Fin (blockRowSize (!r) B)) := ⟨⟨0,by omega⟩⟩
  have hg (i : Fin (blockRowSize (!r) B)) : 1/2 < B.spectralRow (!r) i := by
    have hi : i.val < min B.topSize B.bottomSize := hr ▸ i.isLt
    simpa only [spectralRow,padded,dif_pos hi] using hx ⟨i.val,hi⟩
  obtain ⟨i,hi⟩ := BalancedTrace.boundary_minimum hg
  exact ⟨_,(hi.block (B.rowOffset_range hb r).1 (ha.trans_lt (hg i))
    (B.spectralRow r)).translate B.content⟩

theorem gap_boundary (hb : B.IsValid) (r : Bool)
    (gap : 1 < h-ℓ) (low : B.content ≤ ℓ)
    (split : ∀ i, B.content + B.exponent i ≤ ℓ ∨ h ≤ B.content + B.exponent i)
    (reach : ∃ i, h ≤ B.content + B.exponent i) :
    ∃ s, h ≤ s ∧ (B.spectralBlock r).Boundary s := by
  let x := B.spectralRow (!r)
  let S := univ.filter fun i ↦ h ≤ B.content + x i
  have hr : min B.topSize B.bottomSize ≤ blockRowSize (!r) B := by
    cases r <;> simp [blockRowSize]
  have hn : S.Nonempty := by
    obtain ⟨j,hj⟩ := reach
    refine ⟨⟨j.val,j.isLt.trans_le hr⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change h ≤ B.content + B.padded j.val
    rwa [padded_pair]
  have hm (i) (hi : i ∈ S) : h ≤ B.content + x i := (mem_filter.mp hi).2
  have hs (j) (hj : j ∉ S) : B.content + x j ≤ ℓ := by
    have he : B.content + x j < h :=
      lt_of_not_ge fun e ↦ hj (mem_filter.mpr ⟨mem_univ _,e⟩)
    simp only [x,spectralRow,padded] at he ⊢
    split_ifs at he ⊢
    · exact (split _).resolve_right he.not_ge
    linarith
  obtain ⟨i,hi,hg⟩ := BalancedTrace.boundary_gap (x := x)
    (fun j ↦ B.padded_nonneg hb j) hn (fun j hj ↦ by linarith [hm _ hj])
      (fun i hi j hj ↦ by linarith [hm _ hi,hs _ hj])
  obtain ⟨ha,ha'⟩ := B.rowOffset_range hb r
  exact ⟨x i + B.content,by linarith [hm _ hi],
    (hg.block ha (show B.rowOffset r < x i by linarith [hm _ hi])
      (B.spectralRow r)).translate B.content⟩

theorem below_boundary (hb : B.IsValid) (r : Bool)
    (gap : 1 < h-ℓ) (low : B.content ≤ ℓ) (small : ∀ i, B.content + B.exponent i ≤ ℓ)
    {s : ℝ} (hs : h ≤ s) :
    (B.spectralBlock r).Above s := by
  have he (u : Bool) : BalancedTrace.Above (B.spectralRow u) (s-B.content) := by
    refine ⟨by linarith,?_,?_⟩
    · intro i
      simp only [spectralRow,padded]
      split
      · rename_i hi
        linarith [small ⟨i.val,hi⟩]
      linarith
    · intro i
      change 1 < s-B.content + B.padded i
      linarith [B.padded_nonneg hb i]
  obtain ⟨ha,ha'⟩ := B.rowOffset_range hb r
  have g := ((he (!r)).block (he r) ha ha').translate B.content
  rwa [sub_add_cancel] at g

end UnitaryBlock

end ClassicalFPP
