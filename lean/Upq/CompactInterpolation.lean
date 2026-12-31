import Upq.TauCetiHeight

/-! # Interpolation between highest weight lines

Apply the product argument of Tau Ceti's GeneralLinear/Uniqueness
to the graph of a linear map on the entire highest space. The projection
onto the source has zero kernel by separation of heights and the
highest vector property of the target isotype.
-/

noncomputable section
namespace Upq
open Upq.Compact
variable {p q : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {E : Action p q V} {F : Action p q W}
    {μ : Dominant p q} {w : W} {f : Module.Dual ℂ V}

namespace Compact

inductive TopGraph (E : Action p q V) (F : Action p q W) (μ : Dominant p q)
    (f : Module.Dual ℂ V) (w : W) : V → W → Prop
  | gen {x} (hx : x ∈ highest E μ) : TopGraph E F μ f w x (f x • w)
  | add {x y z u} : TopGraph E F μ f w x y → TopGraph E F μ f w z u →
      TopGraph E F μ f w (x+z) (y+u)
  | smul (c : ℂ) {x y} : TopGraph E F μ f w x y → TopGraph E F μ f w (c • x) (c • y)
  | lower {i j} (h : Precedes j i) (hne : i ≠ j) {x y} : TopGraph E F μ f w x y →
      TopGraph E F μ f w (E i j x) (F i j y)

namespace TopGraph
variable {x : V} {y : W}

theorem zero : TopGraph E F μ f w 0 0 := by
  simpa using (gen (F := F) (w := w) (f := f) ((highest E μ).zero_mem))

theorem sub {z : V} {u : W} (h : TopGraph E F μ f w x y) (g : TopGraph E F μ f w z u) :
    TopGraph E F μ f w (x-z) (y-u) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem stable (hr : Rational E) (hs : Rational F) (hw : w ∈ highest F μ)
    (h : TopGraph E F μ f w x y) :
    ∀ i j, sign i = sign j → TopGraph E F μ f w (E i j x) (F i j y) := by
  induction h with
  | @gen x hx =>
    intro i j hij
    by_cases e : Precedes i j
    · rw [hx _ _ e,map_smul,hw _ _ e,smul_comm]
      exact .smul _ (.gen hx)
    · have hji : Precedes j i := by
        cases i <;> cases j <;> first | exact le_of_not_ge e | norm_num [sign] at hij
      exact .lower hji (fun he ↦ e (he ▸ hji)) (.gen hx)
  | add _ _ ha hb =>
    intro i j hij; rw [map_add,map_add]; exact .add (ha _ _ hij) (hb _ _ hij)
  | smul c _ ih =>
    intro i j hij; rw [map_smul,map_smul]; exact .smul _ (ih _ _ hij)
  | @lower a b hba hne x y _ ih =>
    intro i j hij
    have hab := (same_row hba).symm
    rw [sub_eq_iff_eq_add.mp (hr.bracket _ _ _ _ hij hab x),
      sub_eq_iff_eq_add.mp (hs.bracket _ _ _ _ hij hab y)]
    refine .add (.sub ?_ ?_) (.lower hba hne (ih _ _ hij))
    · split
      · subst j; exact ih _ _ (hij.trans hab)
      · exact zero
    · split
      · subst i; exact ih _ _ (hab.trans hij)
      · exact zero

theorem levels (hr : Rational E) (hs : Rational F) (hw : w ∈ highest F μ)
    (h : TopGraph E F μ f w x y) :
    ∃ z ∈ highest E μ, x - z ∈ later E μ ∧ y - f z • w ∈ later F μ := by
  induction h with
  | gen hx => exact ⟨_,hx,by simp,by simp⟩
  | add _ _ ha hb =>
    obtain ⟨a,ha,hx,hy⟩ := ha
    obtain ⟨b,hb,hz,hu⟩ := hb
    refine ⟨a+b,Submodule.add_mem _ ha hb,?_,?_⟩
    · rw [add_sub_add_comm]; exact Submodule.add_mem _ hx hz
    · rw [map_add,add_smul,add_sub_add_comm]; exact Submodule.add_mem _ hy hu
  | smul c _ ih =>
    obtain ⟨a,ha,hx,hy⟩ := ih
    refine ⟨c • a,Submodule.smul_mem _ _ ha,?_,?_⟩
    · rw [← smul_sub]; exact Submodule.smul_mem _ _ hx
    · rw [map_smul,smul_assoc,← smul_sub]; exact Submodule.smul_mem _ _ hy
  | @lower i j hij hne x y _ ih =>
    obtain ⟨a,ha,hx,hy⟩ := ih
    refine ⟨0,Submodule.zero_mem _,?_,?_⟩
    · rw [sub_zero]
      exact lower_moves hr hij hne (Submodule.mem_sup.mpr ⟨a,ha,x-a,hx,add_sub_cancel _ _⟩)
    · rw [map_zero,zero_smul,sub_zero]
      exact lower_moves hs hij hne (Submodule.mem_sup.mpr
        ⟨_,Submodule.smul_mem _ (f a) hw,_,hy,add_sub_cancel _ _⟩)

theorem single (hr : Rational E) (hs : Rational F) (hw : w ∈ highest F μ)
    (h : TopGraph E F μ f w 0 y) : y = 0 := by
  let K : Submodule ℂ W :=
    { carrier := {z | TopGraph E F μ f w 0 z}
      zero_mem' := zero
      add_mem' := fun ha hb ↦ by simpa using TopGraph.add ha hb
      smul_mem' := fun c _ ha ↦ by simpa using TopGraph.smul c ha }
  have hk : Stable F K := by
    intro i j hij z hz
    change TopGraph E F μ f w 0 z at hz
    change TopGraph E F μ f w 0 (F i j z)
    simpa using stable hr hs hw hz i j hij
  have hi : ∀ {a b}, TopGraph E F μ f w a b → b ∈ isotype F μ := by
    intro a b hab
    induction hab with
    | gen _ => exact Submodule.smul_mem _ _ (highest_le _ _ hw)
    | add _ _ ih ij => exact Submodule.add_mem _ ih ij
    | smul _ _ ih => exact Submodule.smul_mem _ _ ih
    | lower e _ _ ih => exact isotype_stable _ _ _ _ (same_row e).symm _ ih
  by_contra hn
  obtain ⟨r⟩ := External.compactResolution hs
  obtain ⟨b,hb,hb',hn'⟩ := r.highest_in μ K hk (fun _ h ↦ hi h)
    ((Submodule.ne_bot_iff _).mpr ⟨y,h,hn⟩)
  obtain ⟨z,hz,ha,hc⟩ := levels hr hs hw (show TopGraph E F μ f w 0 b from hb)
  have ez := Submodule.disjoint_def.mp top_disjoint z hz (by simpa using ha)
  rw [ez,map_zero,zero_smul,sub_zero] at hc
  exact hn' (Submodule.disjoint_def.mp top_disjoint b hb' hc)

end TopGraph

theorem interpolate (hr : Rational E) (hs : Rational F)
    {v : V} (hv : v ∈ highest E μ) (hne : v ≠ 0) (hw : w ∈ highest F μ) :
    ∃ T : V →ₗ[ℂ] W, Intertwines E F T ∧ T v = w := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  let R := TopGraph E F μ f w
  have uniq {x y z} (h : R x y) (h' : R x z) : y = z := by
    have he := h.sub h'
    rw [sub_self] at he
    exact sub_eq_zero.mp (he.single hr hs hw)
  let D : Submodule ℂ V :=
    { carrier := {x | ∃ y, R x y}
      zero_mem' := ⟨0,.zero⟩
      add_mem' := by rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨_,.add ha hb⟩
      smul_mem' := by rintro c _ ⟨a,ha⟩; exact ⟨_,.smul c ha⟩ }
  have hd : isotype E μ ≤ D := by
    refine sInf_le ⟨?_,fun _ h ↦ ⟨_,.gen h⟩⟩
    rintro i j hij _ ⟨a,ha⟩
    exact ⟨_,ha.stable hr hs hw _ _ hij⟩
  obtain ⟨r⟩ := External.compactResolution hr
  choose T hT using (fun x ↦ show ∃ y, R (r.proj μ x) y from hd (r.mem μ x))
  let A : V →ₗ[ℂ] W :=
    { toFun := T
      map_add' := fun a b ↦ uniq (hT _) (by rw [map_add]; exact .add (hT a) (hT b))
      map_smul' := fun c x ↦ uniq (hT _) (by rw [map_smul]; exact .smul c (hT x)) }
  refine ⟨A,?_,uniq (hT v) ?_⟩
  · intro ij x
    apply uniq (hT _)
    rw [r.equivariant μ ij]
    exact (hT x).stable hr hs hw _ _ ij.property
  · rw [r.fixed μ v (highest_le _ _ hv)]
    simpa [hf] using TopGraph.gen (F := F) (w := w) (f := f) hv

end Compact

theorem External.highestHom {E : Action p q V} (hr : Rational E)
    {μ : Dominant p q} {v w : V} (hv : v ∈ highest E μ) (hne : v ≠ 0)
    (hw : w ∈ highest E μ) :
    ∃ T : Module.End ℂ V, Intertwines E E T ∧ T v = w :=
  interpolate hr hr hv hne hw

end Upq
