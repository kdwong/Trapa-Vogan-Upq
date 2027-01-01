import Upq.Aq.MethodPairs
import Upq.Aq.PrincipalReindex

/-! # The compact factor in the real induction formula -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n r s : ℕ} {d : UnitaryBlockDatum p q} {e : UnitaryBlockDatum r s}
  {J : Columns}

open Angular Pf

theorem residual_zero {h : ℕ} (he : (unordered d).singles = steps h)
    (u : Fin h ≃ UpperSlot d) {κ : Weight h} (hd : Antitone κ)
    (hu : ∀ i, (d.block (u i).val).content = (κ i:ℝ) + rho h i) : κ = 0 := by
  obtain ⟨e,he⟩ := matched_upper he
  let f (i : Fin h) := (κ i:ℝ) + rho h i
  have ht : Antitone f := by
    intro i j hij
    have hl : (i.val:ℝ) ≤ j.val := by exact_mod_cast hij
    exact add_le_add (by exact_mod_cast hd hij) (by unfold rho; linarith)
  have hr : Antitone (rho h) := by
    intro i j hij
    have hl : (i.val:ℝ) ≤ j.val := by exact_mod_cast hij
    unfold rho; linarith
  have hh : f ∘ (e.trans u.symm) = rho h := by
    funext i
    dsimp only [Function.comp_apply,f]
    rw [← hu]
    simp [he]
  have hs := (enum_comp (e.trans u.symm) f)
  rw [hh,enum_ofFn,enum_ofFn,Multiset.coe_eq_coe] at hs
  have h₁ := List.ofFn_injective (hs.eq_of_pairwise' (r := (· ≥ ·))
    (List.pairwise_ofFn.mpr fun _ _ h ↦ hr h.le)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ ht h.le))
  funext i
  have h₂ := congrFun h₁ i
  simpa [f] using h₂.symm

theorem trivial_residual {h : ℕ} {L : Space h} (hl : L.Simple 0) :
    ∃ e : L.V ≃ₗ[ℂ] ℂ, ∀ i j v, e (L.E i j v) = 0 := by
  have h₀ := Space.unit_simple (n := h)
  have ht : (1 : ℂ) ∈ (Space.unitType h).weight 0 :=
    fun i ↦ by simp [Space.unitType]
  obtain ⟨e,x,hx⟩ := Space.External.highestCopy hl h₀.rational ht one_ne_zero (fun _ _ _ ↦ rfl)
  let f : L.V →ₗ[ℂ] ℂ := e.f
  have hi : Function.Injective f := (e.f.isometryOfInner e.isometry).injective
  have ho : Function.Surjective f := by
    intro y
    exact ⟨y • x,by rw [map_smul,show f x = 1 from hx,smul_eq_mul,mul_one]⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,ho⟩,fun i j v ↦ (e.equiv i j v).symm⟩

end Upq.Aq.Blocks
end
