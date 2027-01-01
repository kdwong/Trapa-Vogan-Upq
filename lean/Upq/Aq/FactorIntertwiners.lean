import Upq.Aq.LeviMultiplicity

/-! # Evaluation on restriction to one direct factor of the Levi subgroup -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Submodule
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q r s : ℕ} {G : UnitaryPair p q} {K : UnitaryPair r s}
  {I : Columns} {P : Parabolic G I} {Z : Representations.{0} P.pair}
  {k : Fin I.length} {T : Representations.{0} K.pair}
  (u : Nest.Within P.layout k r s)

namespace Multiplicity
local notation "Site" => Fin (r+s) × Fin (r+s)

theorem commutes {i j : Fin (p+q)} (h : P.layout.block i = P.layout.block j)
    (hi : P.layout.block i ≠ k) (a : Site) :
    Commute (Z.action (P.unitAt h)) (large u Z a) := by
  have hj : P.layout.block j ≠ k := h ▸ hi
  have h₁ : j ≠ u.idx a.1 := fun e ↦ hj (e.symm ▸ u.member a.1)
  have h₂ : u.idx a.2 ≠ i := fun e ↦ hi (e ▸ u.member a.2)
  have h₃ : ⁅P.unitAt h,P.unitAt ((u.member a.1).trans (u.member a.2).symm)⁆ = 0 := by
    apply Subtype.ext
    simpa only [if_neg h₁,if_neg h₂.symm,sub_zero] using!
      G.coords.generator_bracket i j (u.idx a.1) (u.idx a.2)
  change _ * _ = _ * _
  exact sub_eq_zero.mp (show ⁅Z.action (P.unitAt h),large u Z a⁆ = 0 by
    unfold large
    rw [← Z.action.map_lie,h₃,map_zero])

theorem stable_unit {i j : Fin (p+q)} (h : P.layout.block i = P.layout.block j)
    (x : T.V) (f : space u K T Z) :
    Z.action (P.unitAt h) (f.val x) ∈ LinearMap.range (evaluation u K T Z) := by
  by_cases hi : P.layout.block i = k
  · obtain ⟨i,rfl⟩ := (u.range i).mpr hi
    obtain ⟨j,rfl⟩ := (u.range j).mpr (h.symm.trans hi)
    exact ⟨small K T (i,j) x ⊗ₜ[ℂ] f,f.property (i,j) x⟩
  let g : space u K T Z := ⟨(Z.action (P.unitAt h)).comp f.val,fun a v ↦ by
    rw [LinearMap.comp_apply,f.property a v]
    exact LinearMap.congr_fun (commutes (Z := Z) u h hi a).eq (f.val v)⟩
  exact ⟨x ⊗ₜ[ℂ] g,rfl⟩

theorem stable (X : P.levi) (v : Z.V) (hv : v ∈ LinearMap.range (evaluation u K T Z)) :
    Z.action X v ∈ LinearMap.range (evaluation u K T Z) := by
  obtain ⟨w,rfl⟩ := hv
  let S := LinearMap.range (evaluation u K T Z)
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact S.zero_mem
  | add _ _ hv hw => rw [map_add,map_add]; exact S.add_mem hv hw
  | tmul x f =>
    rw [P.as_sum X]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    refine S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ S.smul_mem _ ?_
    rw [Parabolic.matrixUnit]
    split
    · exact stable_unit u _ x f
    rw [map_zero,LinearMap.zero_apply]
    exact S.zero_mem

theorem onto (hi : Z.IsIrreducible) (f : space u K T Z) (hf : Function.Injective f.val)
    (hn : Nontrivial T.V) : Function.Surjective (evaluation u K T Z) := by
  let := Z.coaction
  let S := (show ConnectedPair P.pair from P.realized.connected).stable Z
    (LinearMap.range (evaluation u K T Z)) (stable u)
  rw [← LinearMap.range_eq_top]
  rcases hi.2 S.carrier S.stable with he|he
  · obtain ⟨x,hx⟩ := exists_ne (0 : T.V)
    have hm : f.val x ∈ S.carrier := (show f.val x ∈ LinearMap.range (evaluation u K T Z)
      from ⟨x ⊗ₜ[ℂ] f,rfl⟩)
    rw [he,TauCeti.Subcomodule.mem_bot] at hm
    exact (hx (hf (hm.trans (map_zero _).symm))).elim
  exact TauCeti.Subcomodule.toSubmodule_eq_top.mpr he

end Multiplicity

/-- Restriction to the indicated simple factor is the full isotypic
module, with its canonical multiplicity space. -/
def TensorFactor {I : Columns} (P : Parabolic G I) (Z : Representations.{0} P.pair)
    (k : Fin I.length) {r s : ℕ} (K : UnitaryPair r s) (T : Representations.{0} K.pair) : Prop :=
  ∃ u : Nest.Within P.layout k r s, I[k].r = r ∧ I[k].s = s ∧
    Function.Bijective (Multiplicity.evaluation u K T Z)

theorem Contains.tensor (hi : Z.IsIrreducible) (ht : T.IsHarishChandra) (hs : T.IsIrreducible)
    {μ : Dominant r s} (hμ : K.Occurs T μ) (h : Contains P Z k K T) : TensorFactor P Z k K T := by
  obtain ⟨u,f,hr,hq,hf,h⟩ := h
  let F : Multiplicity.space u K T Z := ⟨f,fun ij x ↦ (h ij.1 ij.2 x).symm⟩
  exact ⟨u,hr,hq,Multiplicity.faithful u ht hs hμ,Multiplicity.onto u hi F hf hs.1⟩

end Upq.Aq.Blocks
end
