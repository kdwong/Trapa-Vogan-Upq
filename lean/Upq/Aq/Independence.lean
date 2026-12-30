import Upq.Aq.Simultaneous

/-! # Independence of the upper rank and of the common origin -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Aq.Correspondence
open Angular

variable {q : ℕ} {A : Order q} {T : Rows} {C F : Coeff q} {L : Space q}
  (U : Correspondence A C) (V : Correspondence A F) (ha : A.Presents T)

theorem nonzero (ha : A.Presents T) :
    ∃ (L : Space q) (_ : L.Rational) (x : L.V) (S : L.V →ₗ[ℂ] C.V),
      U.represents L S x ∧ ∃ v, U.H (S v) (S v) ≠ 0 := by
  obtain ⟨L,hl,x,S,hs,h₀,_⟩ := U.lowest ha
  refine ⟨L,hl.rational,x,S,hs,?_⟩
  by_contra! h
  simp [tracePair_apply,h] at h₀

theorem total (ha : A.Presents T) (x : C.V) : ∃ y, (x,y) ∈ U.relation V := by
  let R := U.relation V
  let S := R.map (LinearMap.fst ℂ C.V F.V)
  have he (x : C.V) : x ∈ S ↔ ∃ y, (x,y) ∈ U.relation V := by
    constructor
    · rintro ⟨⟨u,v⟩,hu,rfl⟩
      exact ⟨v,hu⟩
    · rintro ⟨y,hy⟩
      exact ⟨(x,y),hy,rfl⟩
  have hs : C.Stable S := by
    constructor
    · intro i j u hu
      obtain ⟨v,hv⟩ := (he u).mp hu
      exact (he _).mpr ⟨_,U.stableD V i j hv⟩
    · intro z i j u hu
      obtain ⟨v,hv⟩ := (he u).mp hu
      exact (he _).mpr ⟨_,U.stableP V z i j hv⟩
  have hn : S ≠ ⊥ := by
    obtain ⟨L,hl,w,B,hb,v,hv⟩ := U.nonzero ha
    obtain ⟨B',hb'⟩ := V.realize _ hl _ (U.weight hb)
    refine S.ne_bot_iff.mpr ⟨B v,(he _).mpr ⟨B' v,Submodule.subset_span
      ⟨L,hl,w,B,B',hb,hb',v,rfl⟩⟩,?_⟩
    exact fun h ↦ hv (by rw [h,map_zero])
  exact (he x).mp (by rw [U.simple.2 S hs hn]; exact Submodule.mem_top)

theorem single (ha : A.Presents T) {x : C.V} (hx : (x,0) ∈ U.relation V) : x = 0 := by
  let S := (U.relation V).comap (LinearMap.inl ℂ C.V F.V)
  have hs : C.Stable S := by
    constructor
    · intro i j u hu
      have h := U.stableD V i j (w := (u,0)) hu
      rw [map_zero] at h
      exact h
    · intro z i j u hu
      have h := U.stableP V z i j (w := (u,0)) hu
      rw [map_zero] at h
      exact h
  by_contra h
  have he := U.simple.2 S hs (S.ne_bot_iff.mpr ⟨x,hx,h⟩)
  obtain ⟨L,hl,w,B,hb,v,hv⟩ := U.nonzero ha
  have hy : (B v,0) ∈ U.relation V := show B v ∈ S by rw [he]; exact Submodule.mem_top
  exact hv ((U.same V hy hy).trans (map_zero _))

theorem unique (ha : A.Presents T) {x : C.V} {y y' : F.V}
    (h : (x,y) ∈ U.relation V) (h' : (x,y') ∈ U.relation V) : y = y' := by
  apply sub_eq_zero.mp
  apply V.single U ha
  simpa using U.transpose V ((U.relation V).sub_mem h h')

/-- The span of simultaneous evaluations is the graph of an isometry
intertwining every entry of both actions. -/
theorem compare (ha : A.Presents T) :
    ∃ e : C.Change F 0, ∀ u v, U.H u v = V.H (e.e u) (e.e v) := by
  choose f hf using U.total V ha
  let g : C.V →ₗ[ℂ] F.V := {
    toFun := f
    map_add' := fun x y ↦ U.unique V ha (hf _) ((U.relation V).add_mem (hf x) (hf y))
    map_smul' := fun c x ↦ U.unique V ha (hf _) ((U.relation V).smul_mem c (hf x))
  }
  have hg : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_zero g).mpr
      intro x hx
      apply U.single V ha
      rw [← hx]
      exact hf x
    · intro y
      obtain ⟨x,hx⟩ := V.total U ha y
      exact ⟨x,U.unique V ha (hf x) (V.transpose U hx)⟩
  let a := LinearEquiv.ofBijective g hg
  refine ⟨⟨a,?_,?_⟩,fun u v ↦ U.same V (hf u) (hf v)⟩
  · intro i j x
    simp only [Complex.ofReal_zero,mul_zero,ite_self,zero_smul,add_zero]
    exact U.unique V ha (U.stableD V i j (hf x)) (hf _)
  · intro z i j x
    rw [add_zero]
    exact U.unique V ha (U.stableP V z i j (hf x)) (hf _)

theorem separated (ha : A.Presents T) {x : C.V} (h : ∀ y, U.H x y = 0) : x = 0 := by
  let S : Submodule ℂ C.V := LinearMap.ker U.H
  have he (v : C.V) : v ∈ S ↔ ∀ w, U.H v w = 0 :=
    ⟨fun hv w ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w,
      fun hv ↦ LinearMap.mem_ker.mpr (LinearMap.ext hv)⟩
  have hs : C.Stable S := by
    constructor
    · intro i j v hv
      exact (he _).mpr fun w ↦ (U.adj.lower i j v w).trans ((he _).mp hv _)
    · intro z i j v hv
      exact (he _).mpr fun w ↦ (U.adj.poly z i j v w).trans ((he _).mp hv _)
  by_contra hn
  have ht := U.simple.2 S hs (S.ne_bot_iff.mpr ⟨x,(he _).mpr h,hn⟩)
  obtain ⟨L,_,w,B,_,v,hv⟩ := U.nonzero ha
  exact hv ((he (B v)).mp (by rw [ht]; exact Submodule.mem_top) _)

end Upq.Aq.Correspondence
