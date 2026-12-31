import Upq.Aq.LeviPermutation
import Upq.Aq.LeviTensor

/-! # Alternating characters in one regular chamber -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor

variable {α β : Type} {n : ℕ} [Fintype β] (v : β → Cell)

theorem regular_order (u : β ≃ Fin n) (r : β → ℤ) (hr : chamber (Prod.fst ∘ v) r r)
    (hn : (enum v).Nodup) :
    ∃ π : Perm β, (∀ i, (v (π i)).1 = (v i).1) ∧ chamber (Prod.fst ∘ v) r (Prod.snd ∘ v ∘ π) := by
  let c := Prod.fst ∘ v
  let y := Prod.snd ∘ v
  have hy : chamber c y y := ⟨EulerOperation.enum_regular.mp hn,fun _ _ _ h ↦ h⟩
  obtain ⟨τ,ht,_⟩ := arrange u hr
  obtain ⟨θ,hs,_⟩ := arrange u hy
  have he : c ∘ τ = c ∘ θ := by
    have h : enum (c ∘ τ) = enum (c ∘ θ) := (enum_comp τ c).trans (enum_comp θ c).symm
    rw [enum_ofFn,enum_ofFn] at h
    apply List.ofFn_injective
    apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) _ _ _ (Multiset.coe_eq_coe.mp h)
    · exact fun _ _ _ _ a b ↦ le_antisymm b a
    · exact List.pairwise_ofFn.mpr fun a b ab ↦
        (ht b a ab).elim le_of_lt fun h ↦ h.1.le
    · exact List.pairwise_ofFn.mpr fun a b ab ↦
        (hs b a ab).elim le_of_lt fun h ↦ h.1.le
  let π := τ.symm.trans θ
  have hp : ∀ i, (v (π i)).1 = (v i).1 := by
    intro i
    obtain ⟨j,rfl⟩ := τ.surjective i
    simp only [π,trans_apply,τ.symm_apply_apply]
    exact (congrFun he j).symm
  refine ⟨π,hp,?_,?_⟩
  · intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact π.injective (hy.1 (Prod.ext ((hp i).trans (h₁.trans (hp j).symm))
      h₂))
  intro i j hc hij
  obtain ⟨a,rfl⟩ := τ.surjective i
  obtain ⟨b,rfl⟩ := τ.surjective j
  have hba : b < a := by
    rcases lt_trichotomy b a with h|rfl|h
    · exact h
    · exact (lt_irrefl _ hij).elim
    exact (hij.asymm ((ht b a h).resolve_left hc.le.not_gt).2).elim
  have hab : c (θ a) = c (θ b) := (congrFun he a).symm.trans (hc.trans (congrFun he b))
  simp only [π,Function.comp_apply,trans_apply,τ.symm_apply_apply]
  exact ((hs a b hba).resolve_left hab.not_lt).2

variable [Fintype α] [DecidableEq α] (c : α → ℤ)

theorem numerator_reindex [DecidableEq β] (π : β ≃ α) (x : α → ℤ) :
    rename π (numerator c x) = numerator (c ∘ π) (x ∘ π) := by
  rw [numerator,numerator,map_sum]
  apply Fintype.sum_equiv π.symm.permCongr
  intro σ
  have he : (∀ i, (c ∘ π) (π.symm.permCongr σ i) = (c ∘ π) i) ↔
      ∀ i, c (σ i) = c i := by
    rw [← π.symm.forall_congr_right]
    simp
  simp only [he]
  split
  · rw [rename_single,Perm.sign_permCongr]
    congr 1
    ext i
    simp
  rw [map_zero]

theorem normalized_alternating {p q : ℕ} {G : UnitaryPair p q} {J : Columns}
    (P : Parabolic G J) (u : α ≃ Fin (p+q)) (r : α → ℤ)
    (hu : ∀ i, ((P.layout.block (u i)).val : ℤ) = c i)
    (Z : Representations.{0} P.pair) (hZ : FiniteDimensional ℂ Z.V)
    (σ : Perm α) (h : ∀ i, c (σ i) = c i) :
    rename σ (shiftedCharacter P u c r Z) = (σ.sign:ℤ) • shiftedCharacter P u c r Z := by
  have hs (i) : P.layout.block (u (σ i)) = P.layout.block (u i) := by
    apply Fin.ext
    exact_mod_cast ((hu (σ i)).trans ((h i).trans (hu i).symm))
  rw [shiftedCharacter,map_mul,invariant_inducing P u Z hZ σ hs,numerator_reindex,
    show c ∘ σ = c from funext h,numerator_move c _ σ h,mul_smul_comm]

end Upq.Aq.Pf.WeylTensor
end
