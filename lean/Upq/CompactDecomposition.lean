import Upq.CompactSummand

/-! # Orthogonal decompositions of compact differentials -/

noncomputable section
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ}

def AddBox (γ δ : Weight n) := Antitone δ ∧ ∃ j, δ = γ + box j

namespace Space

/-- Orthogonal decomposition, with a chosen isometric inclusion of each type. -/
structure Decomposition (M : Space n) where
  r : ℕ
  L : Fin r → Space n
  δ : Fin r → Weight n
  simple : ∀ i, (L i).Simple (δ i)
  emb : ∀ i, Embedding (L i) M
  orth : ∀ i j, i ≠ j → ∀ x y, ⟪(emb i).f x,(emb j).f y⟫_ℂ = 0
  complete : ∀ x : M.V, ∃ v : ∀ i, (L i).V, x = ∑ i, (emb i).f (v i)

def Decomposition.Types {M : Space n} (D : M.Decomposition) (P : Weight n → Prop) :=
  (∀ i, P (D.δ i)) ∧ ∀ δ, P δ → ∃ i, D.δ i = δ

variable {M : Space n}

private theorem splitStable (hm : M.Rational) (S : Submodule ℂ M.V) (hs : M.Stable S) :
    ∃ (r : ℕ) (U : Fin r → Submodule ℂ M.V), (∀ i, U i ≤ S) ∧
      (∀ i, ∃ ht : M.Stable (U i), ∃ δ, (M.restrictTo (U i) ht).Simple δ) ∧
      (∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, ⟪x,y⟫_ℂ = 0) ∧
      ∀ x ∈ S, ∃ v : Fin r → M.V, (∀ i, v i ∈ U i) ∧ x = ∑ i, v i := by
  classical
  by_cases h₀ : S = ⊥
  · subst S
    refine ⟨0,Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,?_⟩
    intro x hx
    exact ⟨Fin.elim0,fun i ↦ i.elim0,by simpa using hx⟩
  obtain ⟨T,ht,hn,hT,δ,hd⟩ := hm.summand hs h₀
  have hlt : S ⊓ Tᗮ < S := by
    apply lt_of_le_of_ne inf_le_left
    intro e
    have hle : T ≤ Tᗮ := ht.trans (e ▸ (inf_le_right : S ⊓ Tᗮ ≤ Tᗮ))
    exact hn ((inf_eq_left.mpr hle).symm.trans T.inf_orthogonal_eq_bot)
  obtain ⟨r,U,hu,hδ,ho,he⟩ := splitStable hm (S ⊓ Tᗮ)
    (fun i j x hx ↦ ⟨hs i j x hx.1,hT.perp hm i j x hx.2⟩)
  refine ⟨r+1,Fin.cons T U,?_,?_,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simpa using ht
    | succ i => simpa using (hu i).trans (inf_le_left : S ⊓ Tᗮ ≤ S)
  · intro i
    induction i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact ⟨hT,δ,hd⟩
    | succ i => simpa using hδ i
  · intro i j hij x hx y hy
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ] at hx hy
    · exact False.elim (hij rfl)
    · exact (Submodule.mem_orthogonal _ _).mp (hu _ hy).2 x hx
    · exact (Submodule.mem_orthogonal' _ _).mp (hu _ hx).2 y hy
    · exact ho _ _ (fun h ↦ hij (congrArg Fin.succ h)) x hx y hy
  · intro x hx
    have hp : T.starProjection x ∈ T := (T.orthogonalProjectionOnto x).property
    obtain ⟨v,hv,e⟩ := he (x - T.starProjection x)
      ⟨S.sub_mem hx (ht hp),T.sub_starProjection_mem_orthogonal x⟩
    refine ⟨Fin.cons (T.starProjection x) v,?_,?_⟩
    · intro i; induction i using Fin.cases with
      | zero => simp [hp]
      | succ i => simpa using hv i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [← e,add_sub_cancel]
termination_by Module.finrank ℂ S
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hlt

theorem External.complete (hm : M.Rational) : Nonempty M.Decomposition := by
  obtain ⟨r,U,_,h,ho,he⟩ := splitStable hm ⊤ (fun _ _ _ _ ↦ Submodule.mem_top)
  choose ht δ hs using h
  refine ⟨⟨r,fun i ↦ M.restrictTo (U i) (ht i),δ,hs,
    fun i ↦ ⟨(U i).subtype,fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩,
    fun i j h x y ↦ ho i j h _ x.property _ y.property,?_⟩⟩
  intro x
  obtain ⟨v,hv,e⟩ := he x Submodule.mem_top
  exact ⟨fun i ↦ ⟨v i,hv i⟩,e⟩

end Space
end Upq.Angular
