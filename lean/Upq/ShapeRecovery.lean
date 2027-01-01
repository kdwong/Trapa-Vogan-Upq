import Upq.Shapes

/-! # The four partitions determined by the compact length bounds -/

noncomputable section
open ClassicalFPP
namespace Upq
variable {p q r s : ℕ}

private theorem split_row (h : p+q ≤ r) (w : Fin r → ℝ) (hm : Antitone w)
    (hi : ∀ i, ∃ n : ℤ, w i = n) (hp : ∀ i, 0 < w i → i.val < p)
    (hn : ∀ i, w i < 0 → r-q ≤ i.val) :
    ∃ u : Fin p → ℝ, ∃ v : Fin q → ℝ,
      Antitone u ∧ Antitone v ∧ (∀ i, ∃ n : ℤ, u i = n) ∧ (∀ i, ∃ n : ℤ, v i = n) ∧
      (∀ i, 0 ≤ u i) ∧ (∀ i, v i ≤ 0) ∧ w = attachEnds r u v := by
  let u := w ∘ leftPlace (p := p) (r := r) (by omega)
  let v := w ∘ rightPlace (q := q) (r := r) (by omega)
  refine ⟨u,v,fun _ _ he ↦ hm he,?_,fun _ ↦ hi _,fun _ ↦ hi _,?_,?_,?_⟩
  · intro i j hij
    exact hm (show r - q + i.val ≤ r - q + j.val by omega)
  · intro i
    exact le_of_not_gt fun ht ↦ by have := hn _ ht; simp only [leftPlace_val] at this; omega
  · intro j
    exact le_of_not_gt fun ht ↦ by have := hp _ ht; simp only [rightPlace_val] at this; omega
  funext i
  by_cases hl : i.val < p
  · obtain ⟨j,he⟩ : ∃ j : Fin p, i = leftPlace (by omega) j := ⟨⟨_,hl⟩,rfl⟩
    rw [he]
    exact (attachEnds_left h u v j).symm
  by_cases hr : r - q ≤ i.val
  · obtain ⟨j,he⟩ : ∃ j : Fin q, i = rightPlace (by omega) j :=
      ⟨⟨i.val-(r-q),by omega⟩,Fin.ext (by simp only [rightPlace_val]; omega)⟩
    rw [he]
    exact (attachEnds_right h u v j).symm
  rw [attachEnds_middle u v (by omega) (by omega)]
  exact le_antisymm (le_of_not_gt (mt (hp i) hl)) (le_of_not_gt (mt (hn i) hr))

theorem Fits.shape (hr : p+q ≤ r) (hs : p+q ≤ s) {η : Dominant r s}
    (h : Fits p q η.val) : ∃ Q : Shape p q, η = Q.target r s := by
  obtain ⟨ht,hb,it,ib⟩ := η.property
  obtain ⟨hp,hn,hq,hm⟩ := h
  obtain ⟨u,v,hu,hv,iu,iv,pu,nv,eu⟩ := split_row hr _ ht it hp hn
  obtain ⟨w,z,hw,hz,iw,iz,pw,nz,ew⟩ := split_row (p := q) (q := p) (r := s) (by omega)
    (fun i ↦ η.val.bottom i - ((q:ℝ)-p)) (fun _ _ h ↦ sub_le_sub_right (hb h) _) (by
      intro i
      obtain ⟨m,he⟩ := ib i
      exact ⟨m-(q-p : ℤ),by simp only [he,Int.cast_sub,Int.cast_natCast]⟩)
    (fun i h ↦ hq i (sub_pos.mp h)) (fun i h ↦ hm i (sub_neg.mp h))
  refine ⟨⟨⟨⟨u,w⟩,hu,hw,iu,iw⟩,⟨⟨z,v⟩,hz,hv,iz,iv⟩,
    fun i ↦ by cases i with | inl i => exact pu i | inr j => exact pw j,
    fun i ↦ by cases i with | inl i => exact nz i | inr j => exact nv j⟩,?_⟩
  apply Subtype.ext
  apply entry_injective
  funext i
  cases i with
  | inl i => exact congrFun eu i
  | inr j =>
    change η.val.bottom j = attachEnds s w z j - ((p:ℝ)-q)
    rw [← ew]
    ring

end Upq
end
