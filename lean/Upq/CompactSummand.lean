import Upq.TauCetiIsometry

/-! # Simple summands of a compact differential -/

noncomputable section
open scoped InnerProductSpace
open Finset
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {S : Submodule ℂ L.V}

theorem Stable.perp (hs : L.Stable S) (h : L.Rational) : L.Stable Sᗮ := by
  intro i j x hx
  refine (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ ?_
  rw [← h.hermitian]
  exact (Submodule.mem_orthogonal _ _).mp hx _ (hs j i y hy)

abbrev restrictTo (L : Space n) (S : Submodule ℂ L.V) (hs : L.Stable S) : Space n where
  V := S
  E i j := (L.E i j).restrict (hs i j)

theorem Stable.rational (hs : L.Stable S) (h : L.Rational) : (L.restrictTo S hs).Rational := by
  refine ⟨?_,fun i j x y ↦ h.hermitian i j x y,?_⟩
  · intro i j k l x
    apply Subtype.ext
    split_ifs <;> simpa [*] using h.bracket i j k l x.val
  · let P := S.orthogonalProjectionOnto.toLinearMap
    have fix (x : S) : P x = x := by
      have ht : (x : L.V) - (P x).val ∈ S ⊓ Sᗮ :=
        ⟨S.sub_mem x.property (P x).property,S.sub_starProjection_mem_orthogonal x⟩
      rw [S.inf_orthogonal_eq_bot,Submodule.mem_bot] at ht
      exact Subtype.ext (sub_eq_zero.mp ht).symm
    intro x
    rw [← fix x]
    refine map_mem_of_span P (h.integral x) ?_
    rintro y ⟨γ,hy⟩
    refine Submodule.subset_span ⟨γ,fun i ↦ ?_⟩
    apply Subtype.ext
    apply sub_eq_zero.mp
    have he : L.E i i (P y).val - (γ i : ℂ) • (P y).val ∈ Sᗮ := by
      have ht : y - (P y).val ∈ Sᗮ := S.sub_starProjection_mem_orthogonal y
      have ha := Sᗮ.sub_mem (Sᗮ.smul_mem (γ i : ℂ) ht) (hs.perp h i i _ ht)
      rwa [map_sub,hy i,smul_sub,sub_sub_sub_cancel_left] at ha
    have ht : L.E i i (P y).val - (γ i : ℂ) • (P y).val ∈ S ⊓ Sᗮ :=
      ⟨S.sub_mem (hs i i _ (P y).property) (S.smul_mem _ (P y).property),he⟩
    rwa [S.inf_orthogonal_eq_bot,Submodule.mem_bot] at ht

/-- Among the finitely many weights choose one minimizing the sum of
the coordinates multiplied by their indices. -/
theorem Rational.topVector (h : L.Rational) (hn : ∃ v : L.V, v ≠ 0) :
    ∃ δ, Antitone δ ∧ ∃ v ∈ L.weight δ, v ≠ 0 ∧ ∀ i j, i < j → L.E i j v = 0 := by
  classical
  let A := {γ : Weight n | ∃ v ∈ L.weight γ, v ≠ 0}
  have hf : A.Finite := by
    let T := fun i ↦ {a : ℤ | (L.E i i).HasEigenvalue (a : ℂ)}
    have ht (i) : (T i).Finite :=
      (L.E i i).finite_hasEigenvalue.preimage (Int.cast_injective (α := ℂ)).injOn
    refine (Set.Finite.pi' ht).subset ?_
    rintro γ ⟨v,hv,hv₀⟩ i
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hv i),hv₀⟩)
  have ha : A.Nonempty := by
    obtain ⟨v,hv⟩ := hn
    by_contra e
    have hz : Submodule.span ℂ {w | ∃ γ, w ∈ L.weight γ} ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro w ⟨γ,hw⟩
      change w = 0
      exact (Classical.byContradiction fun hw₀ ↦ e ⟨γ,w,hw,hw₀⟩)
    exact hv (hz (h.integral v))
  let f := fun γ : Weight n ↦ ∑ i, (i.val : ℤ) * γ i
  obtain ⟨δ,⟨v,hv,hv₀⟩,hm⟩ := Set.exists_min_image A f hf ha
  have hk (i j : Fin n) (hij : i < j) : L.E i j v = 0 := by
    by_contra e
    have ht := hm _ ⟨_,h.shift i j hv,e⟩
    have box_sum (k : Fin n) : ∑ i : Fin n, (i.val : ℤ) * box k i = k.val := by simp [box]
    simp only [f,Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
      box_sum] at ht
    omega
  refine ⟨δ,?_,v,hv,hv₀,hk⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|hlt
  · exact le_rfl
  have e := h.bracket i j j i v
  rw [hk _ _ hlt,map_zero,sub_zero,if_pos rfl,if_pos rfl,hv,hv] at e
  have ht : 0 ≤ (⟪L.E j i v,L.E j i v⟫_ℂ).re :=
    inner_self_nonneg (𝕜 := ℂ) (x := L.E j i v)
  rw [← h.hermitian i j,e,inner_sub_left,inner_smul_left,inner_smul_left,
    map_intCast,map_intCast,← sub_mul,inner_self_eq_norm_sq_to_K] at ht
  simp only [RCLike.ofReal_eq_complex_ofReal,Complex.mul_re,Complex.sub_re,Complex.intCast_re,
    Complex.sub_im,Complex.intCast_im,sub_zero,zero_mul] at ht
  have hp : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv₀) _
  norm_cast at ht
  apply sub_nonneg.mp
  exact_mod_cast (nonneg_of_mul_nonneg_left ht hp)

theorem Rational.summand (h : L.Rational) (hs : L.Stable S) (hn : S ≠ ⊥) :
    ∃ T : Submodule ℂ L.V, T ≤ S ∧ T ≠ ⊥ ∧ ∃ ht : L.Stable T, ∃ δ,
      (L.restrictTo T ht).Simple δ := by
  classical
  let A := {T : Submodule ℂ L.V | T ≤ S ∧ T ≠ ⊥ ∧ L.Stable T}
  have ha : A.Nonempty := ⟨S,le_rfl,hn,hs⟩
  let w := measure (fun T : Submodule ℂ L.V ↦ Module.finrank ℂ T)
  let T := w.wf.min A ha
  obtain ⟨hle,ht₀,ht⟩ := show T ∈ A from w.wf.min_mem A ha
  obtain ⟨x,hx,hx₀⟩ := (Submodule.ne_bot_iff _).mp ht₀
  have hr := ht.rational h
  obtain ⟨δ,hd,hu⟩ := hr.topVector ⟨⟨x,hx⟩,fun e ↦ hx₀ (congrArg Subtype.val e)⟩
  refine ⟨T,hle,ht₀,ht,δ,hr,hd,?_,hu⟩
  intro U hU hU₀
  have hi := Submodule.map_injective_of_injective T.subtype_injective
  apply hi
  rw [Submodule.map_subtype_top]
  refine (T.map_subtype_le U).eq_of_not_lt fun e ↦ ?_
  apply w.wf.not_lt_min A ?_ (Submodule.finrank_lt_finrank_of_lt e)
  refine ⟨(T.map_subtype_le U).trans hle,fun r ↦ hU₀ (hi (by rw [r,Submodule.map_bot])),?_⟩
  rintro i j _ ⟨y,hy,rfl⟩
  exact ⟨_,hU i j _ hy,rfl⟩

end Upq.Angular.Space
