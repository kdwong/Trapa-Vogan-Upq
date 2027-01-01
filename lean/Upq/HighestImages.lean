import Upq.CompactInvariants
import Upq.CompactResolution
import Upq.RaisingDegree

/-! # Highest spaces of a sum of compact images -/

noncomputable section
open Submodule ClassicalFPP
namespace Upq.Compact.Split
variable {p q : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {E : Action p q V} {F : Action p q W} {μ ν : Dominant p q} {r : Row p q} {S : Submodule ℂ V}

theorem Word.map {x : V} {f : V →ₗ[ℂ] W} (h : Word E S μ r x)
    (hf : Intertwines E F f) : Word F ⊤ μ r (f x) := by
  induction h with
  | top _ hx => exact .top trivial (hf.map_highest hx)
  | @lower i j he hn _ v _ ih =>
    have e : f (E j i v) = F j i (f v) := hf ⟨(j,i),(same_row he).symm⟩ v
    rw [e]
    exact .lower he hn ih

private theorem Word.initial {x : V} (h : Word E S μ r x)
    (he : r = entry ν.val) (hv : value (entry μ.val) = value (entry ν.val)) :
    x ∈ S ⊓ highest E ν := by
  cases h with
  | top hs hx =>
    have hm : μ = ν := Subtype.ext (entry_injective he)
    exact ⟨hs,hm ▸ hx⟩
  | @lower i j h₁ h₂ r v h =>
    have ht := test_lt μ ν (moveBy r j i) h₁ h₂
    rw [show moveBy (moveBy r j i) i j = r by funext k; unfold moveBy; ring,he] at ht
    have hb : test μ ν r ≤ test μ ν (entry μ.val) :=
      (h.bound ν).elim (fun e ↦ le_of_eq (congrArg _ e)) le_of_lt
    exact False.elim (hv.symm.not_lt ((compare_value _ _).mpr (ht.trans_le hb)))

private theorem image_words {ι : Type} (hr : Rational E) (π : ι → V →ₗ[ℂ] W)
    (ht : Stable E S) :
    span ℂ {v | ∃ i, ∃ x ∈ S, π i x = v} ≤ span ℂ {w | ∃ i μ r x, Word E S μ r x ∧ π i x = w} := by
  refine span_le.mpr ?_
  rintro _ ⟨i,x,h,rfl⟩
  exact (show part E S (fun _ ↦ True) ≤ (span ℂ _).comap (π i) from
    span_le.mpr (by
      rintro v ⟨μ,_,r,hv⟩
      exact subset_span ⟨i,μ,r,v,hv,rfl⟩)) (span_all hr ht h)

/-- Every weight in the span of the images of a stable space occurs
in that space, without a semisimplicity assumption on the target. -/
theorem weight_in_source {ι : Type} (hr : Rational E)
    (π : ι → V →ₗ[ℂ] W) (hp : ∀ i, Intertwines E F (π i))
    (ht : Stable E S) {η : UnitaryWeight p q} {w : W}
    (hw : w ∈ span ℂ {v | ∃ i, ∃ x ∈ S, π i x = v})
    (he : HasWeight F η w) (hn : w ≠ 0) :
    ∃ u ∈ S, HasWeight E η u ∧ u ≠ 0 := by
  let A := {v | ∃ i μ r x, Word E S μ r x ∧ π i x = v}
  have hA := image_words hr π ht
  have wt {i μ r x} (hx : Word E S μ r x) (j) :
      F j j (π i x) = (r j : ℂ) • π i x := by
    rw [← hp i ⟨(j,j),rfl⟩,hx.weight hr j,map_smul]
  have h := weight_part (fun j ↦ F j j) (A := A) (by
    rintro _ ⟨i,μ,r,x,hx,rfl⟩
    exact ⟨_,wt (i := i) hx⟩) (hA hw) he
  by_contra hc
  apply hn
  suffices span ℂ {v | v ∈ A ∧ HasWeight F η v} ≤ ⊥ from this h
  refine span_le.mpr ?_
  rintro _ ⟨⟨i,μ,r,x,hx,rfl⟩,hy⟩
  by_contra hz
  have hne : π i x ≠ 0 := fun h ↦ hz h
  have hs : x ∈ S := part_le (S := S) (P := fun _ ↦ True) ht
    (fun _ _ ↦ inf_le_left) (hx.mem trivial)
  refine hc ⟨x,hs,?_,fun h ↦ hne (by rw [h,map_zero])⟩
  intro j
  rw [hx.weight hr j,smul_left_injective ℂ hne ((wt (i := i) hx j).symm.trans (hy j))]

/-- The highest space of a sum of compact images of a stable submodule
is the sum of the corresponding images of its highest space. -/
theorem highest_submodule_images {ι : Type} (hr : Rational E) (hs : Rational F)
    (π : ι → V →ₗ[ℂ] W) (hp : ∀ i, Intertwines E F (π i))
    (ht : Stable E S) (η : Dominant p q) (N : Submodule ℂ W)
    (hm : ∀ i, ∀ x ∈ S ⊓ highest E η, π i x ∈ N) :
    span ℂ {v | ∃ i, ∃ x ∈ S, π i x = v} ⊓ highest F η ≤ N := by
  let A := {w | ∃ i μ r x, Word E S μ r x ∧ π i x = w}
  have hA := image_words hr π ht
  let D : Option (Index p q) → Module.End ℂ W := fun i ↦ i.elim (cas F) fun j ↦ F j j
  let χ (ν : Dominant p q) (r : Row p q) : Option (Index p q) → ℂ :=
    fun i ↦ i.elim (value (entry ν.val) : ℂ) fun j ↦ (r j : ℂ)
  have ha : ∀ y ∈ A, ∃ a : Option (Index p q) → ℂ, ∀ i, D i y = (a i : ℂ) • y := by
    rintro _ ⟨i,μ,r,x,hx,rfl⟩
    have h := hx.map (hp i)
    exact ⟨χ μ r,fun j ↦ by cases j with
      | none => exact h.scalar hs
      | some k => exact h.weight hs k⟩
  rintro w ⟨h₁,hw⟩
  have he : ∀ i, D i w = χ η (entry η.val) i • w := by
    rintro (_|i)
    · exact cas_top hs (top_wt hw) (top_kill hw)
    exact top_wt hw i
  have ht := weight_part D ha (hA h₁) he
  refine (show span ℂ _ ≤ N from span_le.mpr ?_) ht
  rintro _ ⟨⟨i,μ,r,x,hx,rfl⟩,hy⟩
  by_cases hn : π i x = 0
  · rw [hn]; exact N.zero_mem
  have h := hx.map (hp i)
  exact hm i x (hx.initial (unique_weight hn (h.weight hs) (fun k ↦ hy (some k)))
    (Complex.ofReal_injective (smul_left_injective ℂ hn ((h.scalar hs).symm.trans (hy none)))))

theorem highest_images {ι : Type} (hr : Rational E) (hs : Rational F)
    (π : ι → V →ₗ[ℂ] W) (hp : ∀ i, Intertwines E F (π i))
    (hπ : ⊤ ≤ span ℂ {v | ∃ i x, π i x = v}) (η : Dominant p q) (N : Submodule ℂ W)
    (hm : ∀ i, ∀ x ∈ highest E η, π i x ∈ N) : highest F η ≤ N := by
  have ha := highest_submodule_images hr hs π hp
    (S := ⊤) (fun _ _ _ _ _ ↦ trivial) η N (fun i x hx ↦ hm i x hx.2)
  simp only [mem_top,true_and] at ha
  exact le_trans (le_inf (le_top.trans hπ) le_rfl) ha

end Upq.Compact.Split
end
