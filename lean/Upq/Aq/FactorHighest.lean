import Upq.Aq.FactorFamily

/-! # A common highest vector in the inducing module -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Function
open scoped Classical
namespace Upq.Aq.Blocks.Factors
variable {p q : ℕ} {I : Columns} {G : UnitaryPair p q} {P : Parabolic G I}
  {Z : Representations.{0} P.pair} {F : Factors P} {T : F.Modules}

abbrev Types (F : Factors P) := ∀ i, Dominant (F.r i) (F.s i)

abbrev units (F : Factors P) (Z : Representations.{0} P.pair) (i : Fin I.length) :
    Compact.Action (F.r i) (F.s i) Z.V :=
  fun a b ↦ F.large Z i (finSumFinEquiv a,finSumFinEquiv b)

def Occurs (F : Factors P) (Z : Representations.{0} P.pair) (μ : F.Types) : Prop :=
  ∃ z : Z.V, z ≠ 0 ∧ ∀ i, z ∈ Compact.highest (F.units Z i) (μ i)

private theorem slice_map {f : F.Vectors T → Z.V} {i : Fin I.length}
    (hs : F.Separate T Z f i) (hr : F.Rule T Z f i) (v : F.Vectors T) :
    ∃ g : (T i).V →ₗ[ℂ] Z.V, (∀ x, f (update v i x) = g x) ∧
      ∀ a x, g (F.small T i a x) = F.large Z i a (g x) := by
  obtain ⟨g,hg⟩ := hs v
  refine ⟨g,hg,fun a x ↦ ?_⟩
  simpa only [update_self,update_idem,hg] using hr (update v i x) a

private theorem exchange_one {f : F.Vectors T → Z.V} {i : Fin I.length}
    (hs : F.Separate T Z f i) (hr : F.Rule T Z f i) {v : F.Vectors T} (hv : f v ≠ 0)
    (hi : (T i).IsIrreducible) {x : (T i).V} (hx : x ≠ 0) : f (update v i x) ≠ 0 := by
  obtain ⟨g,hg,ha⟩ := slice_map hs hr v
  rw [hg]
  intro e
  have hk := Multiplicity.simple hi g.ker (fun a y hy ↦ by
    rw [LinearMap.mem_ker,ha,LinearMap.mem_ker.mp hy,map_zero])
    ((Submodule.ne_bot_iff _).mpr ⟨x,e,hx⟩)
  have he : g (v i) = 0 := LinearMap.mem_ker.mp (hk.symm ▸ Submodule.mem_top)
  exact hv (by simpa only [← hg,update_eq_self] using he)

theorem Full.highest (H : F.Full T Z) (hn : Nontrivial Z.V)
    (hc : ∀ i, (T i).IsHarishChandra) (hi : ∀ i, (T i).IsIrreducible)
    {μ : F.Types} (ho : ∀ i, (F.K i).Occurs (T i) (μ i)) : F.Occurs Z μ := by
  choose x hx hx' using fun i ↦ ((F.K i).occurs_iff_highest (T i) (hc i) (μ i)).mp (ho i)
  obtain ⟨f,v,hv,hf,_⟩ := H.on_subset hn univ
  have h (i) := hf i (mem_univ _)
  have hall (s : Finset (Fin I.length)) : ∃ w : F.Vectors T, f w ≠ 0 ∧ ∀ i ∈ s, w i = x i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v,hv,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨w,hw,he⟩ := ih
      refine ⟨update w i (x i),exchange_one (h i).1 (h i).2 hw (hi i) (hx' i),?_⟩
      intro j hj
      by_cases e : j = i
      · subst j; exact update_self ..
      rw [update_of_ne e,he j ((mem_insert.mp hj).resolve_left e)]
  obtain ⟨w,hw,he⟩ := hall univ
  refine ⟨f w,hw,fun i ↦ ?_⟩
  obtain ⟨g,hg,ha⟩ := slice_map (h i).1 (h i).2 w
  have hu : Compact.Intertwines ((F.K i).units (T i)) (F.units Z i) g :=
    fun ij ↦ ha (finSumFinEquiv ij.val.1,finSumFinEquiv ij.val.2)
  have he' : g (x i) = f w := by rw [← hg,← he i (mem_univ _),update_eq_self]
  exact he' ▸ hu.map_highest (hx i)

end Upq.Aq.Blocks.Factors
end
