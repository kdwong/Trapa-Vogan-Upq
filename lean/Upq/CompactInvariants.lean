import Upq.CompactTheory
import Mathlib.Algebra.Lie.Sl2

/-! # Exactness of invariants for the two compact rows -/

noncomputable section
namespace Upq.Compact
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Action p q V}

private def trivialWeight (p q : ℕ) : Dominant p q :=
  ⟨⟨0,0⟩, antitone_const, antitone_const, fun _ ↦ ⟨0, by simp⟩, fun _ ↦ ⟨0, by simp⟩⟩

private theorem highest_trivial {v : V} :
    v ∈ highest E (trivialWeight p q) ↔ ∀ i j, Precedes i j → E i j v = 0 := by
  have hz (i : Index p q) : entry (trivialWeight p q).val i = 0 := by cases i <;> rfl
  change (∀ i j, Precedes i j → E i j v =
    (if i = j then (entry (trivialWeight p q).val i : ℂ) else 0) • v) ↔ _
  simp only [hz, Complex.ofReal_zero, ite_self, zero_smul]

/-- The root string of a highest vector of weight zero has length one. -/
private theorem opposite_kills [FiniteDimensional ℂ V]
    (H e f : Module.End ℂ V) (he : ⁅H,e⁆ = 2 • e) (hf : ⁅H,f⁆ = -(2 • f))
    (hef : ⁅e,f⁆ = H) (v : V) (hH : H v = 0) (hv : e v = 0) : f v = 0 := by
  by_contra hn
  have hh : H ≠ 0 := by
    rintro rfl
    have hz : (2 : ℂ) • f = 0 := by
      simpa only [two_smul] using neg_eq_zero.mp (hf.symm.trans (zero_lie f))
    exact hn (by rw [(smul_eq_zero.mp hz).resolve_left (by norm_num)]; rfl)
  have ht : IsSl2Triple H e f := ⟨hh,hef,he,hf⟩
  have hp : ht.HasPrimitiveVectorWith v (0 : ℂ) :=
    ⟨fun h ↦ hn (by rw [h,map_zero]), by rw [zero_smul]; exact hH, hv⟩
  exact hn (hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp))

private theorem fixed_of_highest_zero (h : Rational E) {v : V}
    (hv : v ∈ highest E (trivialWeight p q)) (i j : Index p q) (hij : sign i = sign j) :
    E i j v = 0 := by
  have hz := highest_trivial.mp hv
  by_cases hle : Precedes i j
  · exact hz i j hle
  have hji : Precedes j i := by
    cases i <;> cases j <;> first | exact le_of_not_ge hle | norm_num [sign] at hij
  have hr (a : Index p q) : Precedes a a := by cases a <;> exact le_rfl
  have hn : i ≠ j := fun e ↦ hle (e ▸ hr i)
  obtain ⟨U,hu,hs,hf⟩ := h.finite v
  let D (a b) (hab : sign a = sign b) : Module.End ℂ U :=
    (E a b).restrict (fun _ ↦ hs a b hab _)
  let H := D j j rfl - D i i rfl
  let e := D j i hij.symm
  let f := D i j hij
  have hbr (a b c d) (hab : sign a = sign b) (hcd : sign c = sign d) (x : U) :
      (⁅D a b hab, D c d hcd⁆ x).val =
        (if b = c then E a d x else 0) - (if a = d then E c b x else 0) :=
    h.bracket a b c d hab hcd x
  have ha (a b) (hab : sign a = sign b) (x : U) : (D a b hab x).val = E a b x := rfl
  suffices f ⟨v,hu⟩ = 0 from congrArg Subtype.val this
  refine opposite_kills H e f ?_ ?_ ?_ _ ?_ ?_
  · ext x
    simp only [H,e,sub_lie,LinearMap.sub_apply,Submodule.coe_sub,hbr]
    simp [hn,Ne.symm hn,two_smul,ha]
  · ext x
    simp only [H,f,sub_lie,LinearMap.sub_apply,Submodule.coe_sub,hbr]
    simp [hn,Ne.symm hn,two_smul,ha,sub_eq_add_neg]
  · ext x
    simp only [H,e,f,hbr,ite_true,LinearMap.sub_apply,Submodule.coe_sub,ha]
  · exact Subtype.ext (sub_eq_zero.mpr ((hz j j (hr j)).trans (hz i i (hr i)).symm))
  · exact Subtype.ext (hz j i hji)

private theorem fixed_of_trivial (h : Rational E) {v : V}
    (hv : v ∈ isotype E (trivialWeight p q)) (i j : Index p q) (hij : sign i = sign j) :
    E i j v = 0 := by
  apply fixed_of_highest_zero h _ i j hij
  apply Submodule.mem_sInf.mp hv
  refine ⟨?_, le_rfl⟩
  intro a b hab w hw
  rw [fixed_of_highest_zero h hw a b hab]
  exact Submodule.zero_mem _

private def withTrivial (E : Action p q V) : Action p q (V × ℂ) :=
  fun i j ↦ (E i j).prodMap 0

private theorem rational_withTrivial (h : Rational E) : Rational (withTrivial E) := by
  constructor
  · intro i j k l hij hkl v
    have hb := h.bracket i j k l hij hkl v.1
    apply Prod.ext <;> split_ifs at * <;> first | exact hb | simp [withTrivial]
  · intro v
    obtain ⟨U,hu,hs,hf⟩ := h.finite v.1
    exact ⟨U.prod ⊤, ⟨hu,Submodule.mem_top⟩,
      fun i j hij _ hw ↦ ⟨hs i j hij _ hw.1,Submodule.mem_top⟩,
      Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hf).prod
        Module.Finite.fg_top)⟩
  · rintro ⟨v,c⟩
    let U := Submodule.span ℂ {w | IntegralVector (withTrivial E) w}
    have hle : Submodule.span ℂ {x | IntegralVector E x} ≤ U.comap (LinearMap.inl ℂ V ℂ) := by
      apply Submodule.span_le.mpr
      rintro w ⟨z,hz⟩
      exact Submodule.subset_span (show IntegralVector (withTrivial E) (w,0) from
        ⟨z,fun i ↦ Prod.ext (hz i) (by simp [withTrivial])⟩)
    have hc : (0,c) ∈ U := Submodule.subset_span
      (show IntegralVector (withTrivial E) (0,c) from ⟨0,by simp [withTrivial]⟩)
    simpa using U.add_mem (show (v,0) ∈ U from hle (h.integral v)) hc

/-- Exactness of invariants. Adjoin a trivial line and apply the canonical
trivial-isotype projection to the submodule of pairs `(v,c)` with
`v - c • x ∈ N`. The projected vector over `1` is the required lift. -/
theorem reynolds (hr : Rational E) (N : Submodule ℂ V) (hst : Stable E N) (x : V)
    (hx : ∀ a b, sign a = sign b → E a b x ∈ N) :
    ∃ y : V, (∀ a b, sign a = sign b → E a b y = 0) ∧ x - y ∈ N := by
  have hf := rational_withTrivial hr
  let R := Classical.choice (External.compactResolution hf)
  let z := trivialWeight p q
  let L := LinearMap.fst ℂ V ℂ - (LinearMap.snd ℂ V ℂ).smulRight x
  have hs : Stable (withTrivial E) (N.comap L) := by
    intro a b hab v hv
    change v.1 - v.2 • x ∈ N at hv
    have hh := hst a b hab _ hv
    rw [map_sub,map_smul] at hh
    change E a b v.1 - (0 : ℂ) • x ∈ N
    rw [zero_smul,sub_zero]
    simpa using N.add_mem hh (N.smul_mem v.2 (hx a b hab))
  have h1 : R.proj z (0,1) = (0,1) := R.fixed z _ (highest_le _ _
    (highest_trivial.mpr (fun i j _ ↦ by simp [withTrivial])))
  have h0 : (R.proj z (x,0)).2 = 0 :=
    R.natural z (LinearMap.ker (LinearMap.snd ℂ V ℂ)) (fun _ _ _ _ _ ↦ rfl) (x,0) rfl
  have h2 : (R.proj z (x,1)).2 = 1 := by
    rw [show (x,(1 : ℂ)) = (x,0) + (0,1) by simp, map_add, h1, Prod.snd_add, h0,zero_add]
  refine ⟨(R.proj z (x,1)).1, fun i j hij ↦
    congrArg Prod.fst (fixed_of_trivial hf (R.mem z (x,1)) i j hij), ?_⟩
  have h := R.natural z _ hs (x,1) (show x - (1 : ℂ) • x ∈ N by simp)
  change (R.proj z (x,1)).1 - (R.proj z (x,1)).2 • x ∈ N at h
  rw [h2,one_smul] at h
  simpa only [neg_sub] using N.neg_mem h

end Upq.Compact
