import Upq.CompactSeparation

/-! # Lifting a highest vector through a quotient -/

noncomputable section
open Finset Submodule
namespace Upq.Compact.Split
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Action p q V} {S W : Submodule ℂ V} {x : V}

variable {ν : Dominant p q}

lemma cas_mem (hs : Stable E S) (hx : x ∈ S) : cas E x ∈ S := by
  rw [cas,LinearMap.add_apply,quad_apply,quad_apply]
  exact add_mem (S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ hs (.inl i) (.inl j) rfl _ (hs (.inl j) (.inl i) rfl _ hx))
    (S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ hs (.inr i) (.inr j) rfl _ (hs (.inr j) (.inr i) rfl _ hx))

lemma cas_map (h : Stable E W) (x : V) :
    W.mkQ (cas E x) = cas (quotient E h) (W.mkQ x) := by
  have ha (i j : Fin p) := quotient_apply h (i := .inl i) (j := .inl j) rfl
  have hd (i j : Fin q) := quotient_apply h (i := .inr i) (j := .inr j) rfl
  simp only [cas,LinearMap.add_apply,quad_apply,map_add,map_sum,ha,hd]

/-- A polynomial in the Casimir that kills a prescribed finite family of higher
eigenvectors and fixes the highest vector modulo the given submodule. -/
lemma clean (hr : Rational E) (hs : Stable E S) (hw : Stable E W)
    (hx : x ∈ S) (ht : W.mkQ x ∈ highest (quotient E hw) ν)
    (t : Finset V) (hts : ↑t ⊆ bigger E ν) :
    ∃ T : Module.End ℂ V, Intertwines E E T ∧ T x ∈ S ∧ W.mkQ (T x) = W.mkQ x ∧
      ∀ y ∈ t, T y = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,fun _ _ ↦ rfl,hx,rfl,by simp⟩
  | @insert v t _ ih =>
    obtain ⟨T,hT,hS,hq,hz⟩ := ih (fun y hy ↦ hts (mem_insert_of_mem hy))
    obtain ⟨b,hb,hv⟩ := hts (mem_insert_self v _)
    let c : ℂ := value (entry ν.val)
    have ne : c - b ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hb.ne)
    let L : Module.End ℂ V := (c - b)⁻¹ • (cas E - (b : ℂ) • LinearMap.id)
    have hL : Intertwines E E L := by
      rintro ⟨⟨i,j⟩,e⟩ y
      change L (E i j y) = E i j (L y)
      simp only [L,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul,map_sub,
        commute_cas hr _ _ e]
    have ct : ∀ y, T (cas E y) = cas E (T y) := by
      intro y
      have he (i j) (e : sign i = sign j) (u) : T (E i j u) = E i j (T u) := hT ⟨(i,j),e⟩ u
      have ha (i j : Fin p) := he (.inl i) (.inl j) rfl
      have hd (i j : Fin q) := he (.inr i) (.inr j) rfl
      simp only [cas,LinearMap.add_apply,quad_apply,map_add,map_sum,ha,hd]
    refine ⟨L.comp T,hL.comp hT,?_,?_,?_⟩
    · exact S.smul_mem _ (S.sub_mem (cas_mem hs hS) (S.smul_mem _ hS))
    · have eq := cas_top (quotient_rat hr hw) (top_wt ht) (top_kill ht)
      simp only [LinearMap.comp_apply,L,LinearMap.smul_apply,LinearMap.sub_apply,
        LinearMap.id_apply,map_smul,map_sub,cas_map hw,hq,eq,← sub_smul]
      exact inv_smul_smul₀ ne _
    · intro y hy
      rw [LinearMap.comp_apply]
      rcases mem_insert.mp hy with rfl|hy
      · have he := ct y
        rw [hv,map_smul] at he
        simp [L,he.symm]
      · rw [hz _ hy,map_zero]

lemma span_all (hr : Rational E) (hs : Stable E S) :
    S ≤ part E S (fun _ ↦ True) := by
  classical
  let W := part E S (fun _ ↦ True)
  have hw : Stable E W := part_stable hr
  by_contra hn
  obtain ⟨ν,v,hv,hvn,hd,hk⟩ := highest_mod hr (fun i j e ↦ hs i j (same_row e)) hw hn
  have ht : W.mkQ v ∈ highest (quotient E hw) ν := by
    intro i j e
    rw [quotient_apply hw (same_row e)]
    split
    · subst j; rw [hd,map_smul]
    · rw [zero_smul]; exact (Submodule.Quotient.mk_eq_zero W).mpr (hk _ _ e ‹_›)
  let J := {ij : Index p q × Index p q // Precedes ij.1 ij.2 ∧ ij.1 ≠ ij.2}
  have step (a : J) : ∃ t : Finset V, (↑t : Set V) ⊆ bigger E ν ∧
      E a.val.1 a.val.2 v ∈ span ℂ (↑t : Set V) := by
    rcases a with ⟨⟨i,j⟩,e,ne⟩
    apply mem_span_finite_of_mem_span
    refine larger hr (hk i j e ne) (shift hr hd (same_row e)) ?_
    intro μ _
    have h := test_lt μ ν (entry ν.val) e ne
    exact ⟨h.le,fun _ ↦ h⟩
  choose t ha hb using step
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨T,hT,hS,hq,hzero⟩ := clean hr hs hw hv ht (univ.biUnion t) (by
    intro w h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ha i hi)
  have ht' : T v ∈ highest E ν := by
    intro i j e
    rw [show E i j (T v) = T (E i j v) from (hT ⟨(i,j),same_row e⟩ v).symm]
    split
    · subst j; rw [hd,map_smul]
    · rw [zero_smul]
      let a : J := ⟨(i,j),e,‹_›⟩
      exact (show span ℂ (↑(t a) : Set V) ≤ LinearMap.ker T from
        span_le.mpr fun w hw ↦ hzero w (mem_biUnion.mpr ⟨a,mem_univ _,hw⟩)) (hb a)
  have hm : T v ∈ W := (Word.top hS ht').mem trivial
  exact hvn ((Submodule.Quotient.mk_eq_zero W).mp
    (hq.symm.trans ((Submodule.Quotient.mk_eq_zero W).mpr hm)))

end Upq.Compact.Split
