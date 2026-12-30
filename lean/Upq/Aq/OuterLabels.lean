import Upq.Aq.Parameters

/-! # The two compact exterior groups of Langlands blocks -/

noncomputable section
open ClassicalFPP
namespace Upq.Aq.Blocks

def point (t : ℤ) : UnitaryBlock := ⟨0,1,t,.trapezoid,fun _ ↦ 0⟩

/-- The two strings, in twice the actual infinitesimal-character coordinates. -/
def highEnd (N m : ℕ) (M : ℤ) : Multiset ℤ :=
  (string (M + ↑(N+m)) m).map (fun k : ℤ ↦ 2*k + 1 - (N+2*m:ℕ))

def lowEnd (N m : ℕ) (M : ℤ) : Multiset ℤ :=
  (string (-M) m).map (fun k : ℤ ↦ 2*k + 1 - (N+2*m:ℕ))

def ends (N m : ℕ) (M : ℤ) : Blocks :=
  (highEnd N m M + lowEnd N m M).map point

variable {p q m N : ℕ} {M : ℤ} {L : Multiset ℤ} {D : Blocks}

theorem nodup_scale (t : ℤ) (n m : ℕ) :
    ((string t m).map (fun k : ℤ ↦ 2*k + 1 - n)).Nodup :=
  (string_nodup t m).map (by intro a b h; dsimp at h; omega)

theorem outer_bounds (h : 0 < M) :
    ∀ t ∈ highEnd N m M, ∀ u ∈ lowEnd N m M, u < t := by
  simp only [highEnd,lowEnd,Multiset.forall_mem_map_iff,mem_string]
  intro i hi j hj
  omega

theorem separated (hv : D.Valid p q) (hs : D.Coordinates (p+q) L)
    (hg : Gaps (p+q) M L) :
    (∀ t ∈ highEnd (p+q) m M, ∀ b ∈ D, b.twiceContent < t) ∧
    (∀ u ∈ lowEnd (p+q) m M, ∀ b ∈ D, u < b.twiceContent) := by
  constructor <;> intro t ht b hb <;>
    obtain ⟨i,hi,j,hj,hl,hr⟩ := hs.bracket hb (hv.2.2.2 b hb).1 <;>
    obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp ht <;>
    have := mem_string.mp hk <;>
    have := hg.2 i hi <;>
    have := hg.2 j hj <;> omega

theorem extend_valid (hv : D.Valid p q) (hs : D.Coordinates (p+q) L)
    (hg : Gaps (p+q) M L) : (ends (p+q) m M + D).Valid p (q+2*m) := by
  obtain ⟨h₁,h₂⟩ := separated (m := m) hv hs hg
  obtain ⟨hp,hq,hd,hv⟩ := hv
  refine ⟨?_,?_,?_,?_⟩
  · simp [ends,Multiset.map_map,Function.comp_def,point,hp]
  · simp [ends,Multiset.map_map,Function.comp_def,point,hq,Multiset.map_const',
      Multiset.sum_replicate,highEnd,lowEnd]
    omega
  · simp only [ends,Multiset.map_add,Multiset.map_map,Function.comp_def,point,
      Multiset.map_id',Multiset.nodup_add]
    refine ⟨⟨nodup_scale _ _ _,nodup_scale _ _ _,Multiset.disjoint_left.mpr ?_⟩,hd,
      Multiset.disjoint_left.mpr ?_⟩
    · intro t ht hu
      exact lt_irrefl _ (outer_bounds hg.1 t ht t hu)
    · intro t ht he
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp he
      rcases Multiset.mem_add.mp ht with h|h
      · exact lt_irrefl _ (h₁ _ h b hb)
      · exact lt_irrefl _ (h₂ _ h b hb)
  · intro b hb
    rcases Multiset.mem_add.mp hb with h|h
    · obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp h
      refine ⟨by simp [point,UnitaryBlock.IsValid]; exact fun _ _ _ ↦ le_rfl,?_⟩
      simp only [point,reduceCtorEq,if_false]
      rcases Multiset.mem_add.mp ht with h|h <;>
        obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h <;> omega
    · obtain ⟨h₀,hb⟩ := hv b h
      exact ⟨h₀,by omega⟩

end Upq.Aq.Blocks
