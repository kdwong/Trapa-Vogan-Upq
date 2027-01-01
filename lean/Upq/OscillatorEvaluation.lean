import Upq.HarmonicInvariants

/-! # Evaluation against a highest vector of the source -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open Upq.Compact PolynomialSpace Submodule
namespace Stage.Actions
variable {F : Stage S r s} (A : F.Actions)

open Split

theorem eval_compact (i j : Index D.p D.q) (h : sign i = sign j)
    (x : D.X.V) (u : F.E.Y) :
    eval (F := F) x (A.U i j u) = eval (F := F) (D.unitAction j i x) u := by
  have h₀ : F.sourceAction i j (F.E.pure u x) ∈ LinearMap.ker F.J.map := by
    rw [F.J.kernel]
    exact subset_span ⟨_,_,rfl⟩
  rw [LinearMap.mem_ker,A.pure_action i j h,map_sub] at h₀
  exact sub_eq_zero.mp h₀

theorem eval_top {μ ν : D.Weight} {x : D.X.V} (hx : x ∈ highest D.unitAction μ)
    {u : F.E.Y} (hu : u ∈ highest A.U ν) (hn : μ ≠ ν) : eval (F := F) x u = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, entry ν.val i ≠ entry μ.val i := by
    by_contra! h
    exact hn (Subtype.ext (entry_injective (funext h)).symm)
  have he := A.eval_compact i i rfl x u
  rw [top_wt hx i,top_wt hu i,map_smul] at he
  change _ = F.J.map (F.E.pure u _) at he
  rw [map_smulₛₗ,Complex.conj_ofReal,map_smul] at he
  have hz : ((entry ν.val i : ℂ) - entry μ.val i) • eval (F := F) x u = 0 := by
    rw [sub_smul,he]
    exact sub_self _
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hi))

theorem eval_restrict {μ : D.Weight} {x : D.X.V} (hx : x ∈ highest D.unitAction μ)
    (N : Submodule ℂ F.J.lift.V) (h : ∀ u ∈ highest A.U μ, eval (F := F) x u ∈ N) :
    ∀ u, eval (F := F) x u ∈ N := by
  have hh : part A.U ⊤ (fun _ ↦ True) ≤ N.comap (eval (F := F) x) := by
    refine span_le.mpr ?_
    rintro v ⟨ν,_,r,hv⟩
    change eval (F := F) x v ∈ N
    cases hv with
    | top _ ht =>
      by_cases he : μ = ν
      · exact h _ (he.symm ▸ ht)
      rw [A.eval_top hx ht he]
      exact zero_mem _
    | lower e ne _ =>
      rw [A.eval_compact _ _ (same_row e).symm,top_kill hx _ _ e ne]
      change F.J.map (F.E.pure _ 0) ∈ N
      rw [map_zero,map_zero]
      exact zero_mem _
  exact fun u ↦ hh (span_all (S := ⊤) A.rational (fun _ _ _ _ _ ↦ trivial) (show u ∈ (⊤ : Submodule ℂ F.E.Y) from trivial))

include A in
theorem eval_total {μ : D.Weight} {x : D.X.V} (hx : x ∈ highest D.unitAction μ) (hn : x ≠ 0)
    (N : Submodule ℂ F.J.lift.V) (h : ∀ u ∈ highest A.U μ, eval (F := F) x u ∈ N) :
    N = ⊤ := by
  let C : Submodule ℂ D.X.V := ⨅ u : F.E.Y, N.comap (F.J.map.comp (F.E.pure u))
  have hc (y) : y ∈ C ↔ ∀ u, eval (F := F) y u ∈ N := mem_iInf _
  have hne : C ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x,(hc x).mpr (A.eval_restrict hx N h),hn⟩
  have he : C = ⊤ := by
    refine (Aq.CompactProduct.stable_dichotomy D.G D.irr C ?_).resolve_left hne
    intro Z y hy
    refine (hc _).mpr fun u ↦ ?_
    have hv := (hc _).mp hy (A.σ (D.G.context.conjugation.lie Z) u)
    rw [A.eval_lie,D.G.context.conjugation.involutive] at hv
    exact N.neg_mem_iff.mp hv
  refine top_unique ((eval_span (F := F)).trans (span_le.mpr ?_))
  rintro _ ⟨y,u,rfl⟩
  exact (hc y).mp (he.symm ▸ mem_top) u

end Stage.Actions
end Upq.Oscillator
end
