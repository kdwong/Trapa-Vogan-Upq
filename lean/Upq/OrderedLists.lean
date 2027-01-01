import Upq.ExchangeAxes
import Upq.InductionSpace

/-! # Recovering the inducing characters and their order -/

noncomputable section
open Equiv
namespace Upq.Picture
open Angular Angular.Order Angular.Transposition
variable {n : ℕ} {s r : Signed n} {i j : Fin n} {x y : ℝ}

theorem exists_ordered (h : (indices s).Perm (List.finRange n)) :
    ∃ (ν : Fin n → ℝ) (σ : Perm (Fin n)), ordered ν σ = s := by
  have hs : s.length = n := by simpa [indices] using h.length_eq
  obtain ⟨f,hf⟩ : ∃ f : Fin n → Fin n × ℝ, List.ofFn f = s := by
    suffices ∀ a : ℕ, s.length = a → ∃ f : Fin a → Fin n × ℝ, List.ofFn f = s from this n hs
    rintro _ rfl
    exact ⟨_,List.ofFn_get s⟩
  let g := fun i ↦ (f i).1
  have hg : Function.Surjective g := by
    intro i
    have hi := h.mem_iff.mpr (List.mem_finRange i)
    rw [indices,← hf,List.map_ofFn,List.mem_ofFn] at hi
    exact hi
  let σ : Perm (Fin n) := Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hg)
  refine ⟨fun i ↦ (f (σ.symm i)).2,σ,?_⟩
  rw [ordered,← List.ofFn_eq_map,← hf]
  congr 1
  funext i
  simp only [Equiv.symm_apply_apply]
  rfl

theorem ordered_pos (ν : Fin n → ℝ) (σ : Perm (Fin n)) (i : Fin n) :
    (indices (ordered ν σ)).idxOf i = (σ.symm i).val := by
  have he : indices (ordered ν σ) = (List.finRange n).map σ := by
    rw [indices,ordered,List.map_map]; rfl
  rw [he]
  have hh := ((List.nodup_finRange n).map σ.injective).idxOf_getElem
    (σ.symm i).val (by simp)
  simpa using hh

theorem ordered_mem {ν : Fin n → ℝ} {σ : Perm (Fin n)} :
    (i,x) ∈ ordered ν σ ↔ ν i = x := by
  rw [ordered,List.mem_map]
  constructor
  · rintro ⟨k,_,hk⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
    rfl
  intro he
  exact ⟨σ.symm i,List.mem_finRange _,by simp [he]⟩

theorem ordered_pair (h : (indices (s ++ (i,x)::(j,y)::r)).Perm (List.finRange n)) :
    ∃ (ν : Fin n → ℝ) (σ τ : Perm (Fin n)), Adjacent σ τ i j ∧ ν i = x ∧ ν j = y ∧
      ordered ν σ = s ++ (i,x)::(j,y)::r ∧ ordered ν τ = s ++ (j,y)::(i,x)::r := by
  have he := (List.Perm.swap (i,x) (j,y) r).append_left s
  have hm := he.map Prod.fst
  obtain ⟨ν,σ,hσ⟩ := exists_ordered h
  obtain ⟨ν',τ,hτ⟩ := exists_ordered (s := s ++ (j,y)::(i,x)::r) (hm.trans h)
  have hν : ν' = ν := by
    funext k
    apply (ordered_mem (σ := τ)).mp
    rw [hτ,he.mem_iff,← hσ,ordered_mem]
  subst ν'
  refine ⟨ν,σ,τ,?_,ordered_mem (σ := σ) |>.mp (by rw [hσ]; simp),
    ordered_mem (σ := σ) |>.mp (by rw [hσ]; simp),hσ,hτ⟩
  have hd := h.nodup_iff.mpr (List.nodup_finRange n)
  rw [indices,List.map_append,List.map_cons,List.map_cons,List.nodup_append] at hd
  have hi : i ∉ indices s := fun hi ↦ hd.2.2 i hi i (by simp) rfl
  have hj : j ∉ indices s := fun hj ↦ hd.2.2 j hj j (by simp) rfl
  have hn : i ≠ j := fun e ↦ (List.nodup_cons.mp hd.2.1).1 (by simp [e])
  have hx (k) : (σ.symm k).val = (indices s ++ i::j::indices r).idxOf k := by
    rw [← ordered_pos ν σ,hσ,indices,List.map_append,List.map_cons,List.map_cons]
    rfl
  have hy (k) : (τ.symm k).val = (indices s ++ j::i::indices r).idxOf k := by
    rw [← ordered_pos ν τ,hτ,indices,List.map_append,List.map_cons,List.map_cons]
    rfl
  constructor
  · simp only [hx,List.idxOf_append_of_notMem hi,List.idxOf_append_of_notMem hj,
      List.idxOf_cons_self,List.idxOf_cons_ne _ hn]
  · apply Fin.ext
    rw [hx,hy,List.idxOf_append_of_notMem hi,List.idxOf_append_of_notMem hj,
      List.idxOf_cons_ne _ hn,List.idxOf_cons_ne _ hn.symm,List.idxOf_cons_self,List.idxOf_cons_self]
  · apply Fin.ext
    rw [hx,hy,List.idxOf_append_of_notMem hi,List.idxOf_append_of_notMem hj,
      List.idxOf_cons_self,List.idxOf_cons_self]
  intro k hki hkj
  apply Fin.ext
  rw [hx,hy]
  by_cases hk : k ∈ indices s
  · rw [List.idxOf_append_of_mem hk,List.idxOf_append_of_mem hk]
  simp only [List.idxOf_append_of_notMem hk,List.idxOf_cons_ne _ hki.symm,List.idxOf_cons_ne _ hkj.symm]

end Upq.Picture
end
