import Upq.Aq.RealAxes
import Upq.CompactExtremes

/-! # Compatibility of compact intertwiners on finite-dimensional submodules -/

noncomputable section
namespace Upq.Aq.Pf.Isotropic.Fibre
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem integral_subspace {ι : Type} (d : ι → Module.End ℂ V)
    {S : Submodule ℂ V} (hs : ∀ i v, v ∈ S → d i v ∈ S)
    (hd : ∀ v, v ∈ Submodule.span ℂ {u | ∃ b : ι → ℤ, ∀ i, d i u = (b i:ℂ) • u})
    (v : S) (R : Submodule ℂ S)
    (hr : ∀ y : S, ∀ b : ι → ℤ, (∀ i, d i y.val = (b i:ℂ) • y.val) → y ∈ R) : v ∈ R := by
  let W := R.map S.subtype
  suffices v.val ∈ W by
    obtain ⟨w,hw,he⟩ := this
    exact (Subtype.ext he : w = v) ▸ hw
  by_contra hn
  obtain ⟨a,y,hy,hny,h⟩ := Compact.Split.separate d
    hs
    (fun w hw ↦ by obtain ⟨b,hb⟩ := hw; exact ⟨fun i ↦ (b i:ℂ),hb⟩)
    (hd v.val) v.property hn
  have he : ∀ i, d i y = a i • y := Compact.Split.mem_eig.mp
    (Submodule.span_le.mpr (fun z hz ↦ Compact.Split.mem_eig.mpr hz.2) h)
  have h₀ : ∃ z, z ≠ 0 ∧ (∃ b : ι → ℤ, ∀ i, d i z = (b i:ℂ) • z) ∧ ∀ i, d i z = a i • z := by
    by_contra hh
    apply hny
    refine Submodule.span_le.mpr ?_ h
    rintro z ⟨hz,he⟩
    by_cases hn : z = 0
    · exact hn.symm ▸ W.zero_mem
    exact False.elim (hh ⟨z,hn,hz,he⟩)
  obtain ⟨z,hz,⟨b,hb⟩,he'⟩ := h₀
  refine hny ⟨⟨y,hy⟩,hr _ b ?_,rfl⟩
  intro i
  change d i y = _
  rw [he i,smul_left_injective ℂ hz ((he' i).symm.trans (hb i))]

end Upq.Aq.Pf.Isotropic.Fibre

namespace Upq.Compact
open scoped Classical
variable {p q : ℕ} {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] {E : Action p q V} {F : Action p q U}
  {S L : Submodule ℂ V}

def Stable.action (hs : Stable E S) : Action p q S :=
  fun i j ↦ if e : sign i = sign j then (E i j).restrict (hs i j e) else 0

theorem Stable.coe (hs : Stable E S) {i j} (e : sign i = sign j) (v : S) :
    (hs.action i j v).val = E i j v.val := by
  rw [Stable.action,dif_pos e]; rfl

theorem Stable.inclusion (hs : Stable E S) :
    Intertwines hs.action E S.subtype := fun ij v ↦ hs.coe ij.property v

theorem Stable.rational [FiniteDimensional ℂ S] (hs : Stable E S) (hr : Rational E) :
    Rational hs.action := by
  refine ⟨?_,fun v ↦ ⟨⊤,Submodule.mem_top,fun _ _ _ _ _ ↦ Submodule.mem_top,
    inferInstance⟩,?_⟩
  · intro i j k l e f v
    apply Subtype.ext
    rw [Submodule.coe_sub,hs.coe e,hs.coe f,hs.coe f,hs.coe e,hr.bracket i j k l e f,
      Submodule.coe_sub]
    congr 1
    · split
      · subst k; exact (hs.coe (e.trans f) v).symm
      · rfl
    · split
      · subst l; exact (hs.coe (f.trans e) v).symm
      · rfl
  intro v
  refine Aq.Pf.Isotropic.Fibre.integral_subspace (fun i ↦ E i i) (fun i ↦ hs i i rfl)
    hr.integral v _ ?_
  intro y b hy
  exact Submodule.subset_span ⟨b,fun i ↦ Subtype.ext ((hs.coe rfl y).trans (hy i))⟩

theorem Stable.join (hs : Stable E S) (hl : Stable E L) : Stable E (S ⊔ L) := by
  intro i j e v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hs i j e x hx,_,hl i j e y hy,rfl⟩

/-- A map into a compact induced representation is uniquely determined
on the directed union of its finite-dimensional test modules. -/
theorem Rational.extend (hr : Rational E) (ev : U →ₗ[ℂ] W) (f : V →ₗ[ℂ] W)
    (hl : ∀ (S : Submodule ℂ V) [FiniteDimensional ℂ S] (hs : Stable E S),
      ∃! g : S →ₗ[ℂ] U, Intertwines hs.action F g ∧ ev.comp g = f.comp S.subtype) :
    ∃! g : V →ₗ[ℂ] U, Intertwines E F g ∧ ev.comp g = f := by
  choose A ha hs hf using hr.finite
  let g (x : V) := (hl (A x) (hs x)).choose ⟨x,ha x⟩
  have compat {S L : Submodule ℂ V} [FiniteDimensional ℂ S] [FiniteDimensional ℂ L]
      (s : Stable E S) (l : Stable E L) (e : S ≤ L) (v : S) :
      (hl S s).choose v = (hl L l).choose (Submodule.inclusion e v) := by
    have hi : Intertwines s.action l.action (Submodule.inclusion e) := by
      rintro ⟨⟨i,j⟩,h⟩ x
      exact Subtype.ext ((s.coe h x).trans (l.coe h (Submodule.inclusion e x)).symm)
    have h := (hl L l).choose_spec.1
    have he := (hl S s).choose_spec.2 ((hl L l).choose.comp (Submodule.inclusion e))
      ⟨h.1.comp hi,by rw [← LinearMap.comp_assoc,h.2]; rfl⟩
    exact DFunLike.congr_fun he.symm v
  have local_eq {S : Submodule ℂ V} [FiniteDimensional ℂ S] (s : Stable E S)
      (x : V) (hx : x ∈ S) : g x = (hl S s).choose ⟨x,hx⟩ :=
    (compat (hs x) ((hs x).join s) le_sup_left ⟨x,ha x⟩).trans
      (compat s ((hs x).join s) le_sup_right ⟨x,hx⟩).symm
  let G : V →ₗ[ℂ] U :=
    { toFun := g
      map_add' := by
        intro x y
        let S := A x ⊔ A y
        have t := (hs x).join (hs y)
        have hx : x ∈ S := Submodule.mem_sup_left (ha x)
        have hy : y ∈ S := Submodule.mem_sup_right (ha y)
        rw [local_eq t _ (S.add_mem hx hy),local_eq t x hx,local_eq t y hy,← map_add]
        rfl
      map_smul' := by
        intro c x
        rw [local_eq (hs x) _ ((A x).smul_mem c (ha x)),local_eq (hs x) x (ha x),
          RingHom.id_apply,← map_smul]
        rfl }
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · rintro ⟨⟨i,j⟩,e⟩ x
    change g (E i j x) = F i j (g x)
    rw [local_eq (hs x) _ (hs x i j e _ (ha x))]
    have h := (hl (A x) (hs x)).choose_spec.1.1 ⟨(i,j),e⟩ ⟨x,ha x⟩
    exact (congrArg (hl (A x) (hs x)).choose (Subtype.ext ((hs x).coe e ⟨x,ha x⟩).symm)).trans h
  · exact LinearMap.ext fun x ↦ DFunLike.congr_fun (hl (A x) (hs x)).choose_spec.1.2 ⟨x,ha x⟩
  rintro L ⟨hL,hf⟩
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun
    ((hl (A x) (hs x)).choose_spec.2 (L.comp (A x).subtype)
      ⟨hL.comp (hs x).inclusion,by rw [← LinearMap.comp_assoc,hf]⟩) ⟨x,ha x⟩

end Upq.Compact
