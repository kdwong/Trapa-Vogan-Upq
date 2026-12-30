import Upq.CompactTheory
import Mathlib.Tactic.Abel

/-! # Local finiteness and integral weights of the two compact tensors -/

noncomputable section
open Finset
namespace Upq.Compact
open Upq.TensorPair
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Action p q V}

theorem Stable.dual_copies {S : Submodule ℂ V} (h : Stable E S) :
    Stable (dual E) (copies (Index p q) S) := by
  intro i j hij x hx k
  rw [dual_apply]
  exact S.sub_mem (h _ _ hij _ (hx k)) (by split; exact hx i; exact S.zero_mem)

theorem Stable.defining_copies {S : Submodule ℂ V} (h : Stable E S) :
    Stable (defining E) (copies (Index p q) S) := by
  intro i j hij x hx k
  rw [defining_apply]
  exact S.add_mem (h _ _ hij _ (hx k)) (by split; exact hx j; exact S.zero_mem)

theorem finite_copies (ι : Type) [Fintype ι] (S : Submodule ℂ V) [FiniteDimensional ℂ S] :
    FiniteDimensional ℂ (copies ι S) := by
  let L : copies ι S →ₗ[ℂ] (ι → S) :=
    { toFun := fun x i ↦ ⟨x.val i,x.property i⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  exact FiniteDimensional.of_injective L (by
    intro x y h
    exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i)))

theorem finite_family {ι : Type} [Fintype ι] (hE : Rational E) (x : ι → V) :
    ∃ S : Submodule ℂ V, x ∈ copies ι S ∧ Stable E S ∧ FiniteDimensional ℂ S := by
  choose S hx hs hf using fun i ↦ hE.finite (x i)
  refine ⟨⨆ i, S i, fun i ↦ Submodule.mem_iSup_of_mem i (hx i), ?_, ?_⟩
  · intro a b hab v hv
    apply Submodule.iSup_induction S hv (motive := fun y ↦ E a b y ∈ ⨆ i, S i)
    · exact fun i y hy ↦ Submodule.mem_iSup_of_mem i (hs i a b hab y hy)
    · simp
    · exact fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy
  · exact Module.Finite.iff_fg.mpr (Submodule.fg_iSup S (fun i ↦ Module.Finite.iff_fg.mp (hf i)))

theorem integral_tensor (hE : Rational E) (F : Action p q (Index p q → V))
    (h : ∀ i x, IntegralVector E x → IntegralVector F (Pi.single i x)) (v : Index p q → V) :
    v ∈ Submodule.span ℂ {u | IntegralVector F u} := by
  let U := Submodule.span ℂ {u | IntegralVector F u}
  rw [← univ_sum_single v]
  apply U.sum_mem
  intro i _
  let L := LinearMap.single ℂ (fun _ : Index p q ↦ V) i
  have hle : Submodule.span ℂ {x | IntegralVector E x} ≤ U.comap L :=
    Submodule.span_le.mpr (fun x hx ↦ Submodule.subset_span (h i x hx))
  exact hle (hE.integral _)

theorem Rational.dual_rep (hE : Rational E) : Rational (dual E) := by
  constructor
  · intro i j k l hij hkl x
    ext t
    have h := hE.bracket i j k l hij hkl (x t)
    simp only [Pi.sub_apply, ite_apply, dual_apply, Pi.zero_apply, map_sub,
      sub_eq_iff_eq_add.mp h, eq_comm (a := k) (b := j)]
    split_ifs <;> try simp only [map_zero]
    all_goals abel
  · intro x
    obtain ⟨S,hx,hs,hf⟩ := finite_family hE x
    exact ⟨_,hx,hs.dual_copies,finite_copies _ S⟩
  · apply integral_tensor hE
    rintro i x ⟨z,hz⟩
    refine ⟨fun k ↦ z k - (if k = i then 1 else 0), fun k ↦ ?_⟩
    ext j
    by_cases hk : k = i
    · subst k
      by_cases hj : j = i <;> simp [hj, hz, sub_smul]
    · by_cases hj : j = i
      · subst j
        simp [hk, Ne.symm hk, hz]
      · simp [hk,hj]

theorem Rational.defining_rep (hE : Rational E) : Rational (defining E) := by
  constructor
  · intro i j k l hij hkl x
    ext t
    have h := hE.bracket i j k l hij hkl (x t)
    simp only [Pi.sub_apply, ite_apply, defining_apply, Pi.zero_apply, map_add,
      sub_eq_iff_eq_add.mp h, eq_comm (a := l) (b := i)]
    split_ifs <;> try simp only [map_zero]
    all_goals abel
  · intro x
    obtain ⟨S,hx,hs,hf⟩ := finite_family hE x
    exact ⟨_,hx,hs.defining_copies,finite_copies _ S⟩
  · apply integral_tensor hE
    rintro i x ⟨z,hz⟩
    refine ⟨fun k ↦ z k + (if k = i then 1 else 0), fun k ↦ ?_⟩
    ext j
    by_cases hk : k = i
    · subst k
      by_cases hj : j = i <;> simp [hj, hz, add_smul]
    · by_cases hj : j = i
      · subst j
        simp [hk, Ne.symm hk, hz]
      · simp [hk,hj]

end Upq.Compact
