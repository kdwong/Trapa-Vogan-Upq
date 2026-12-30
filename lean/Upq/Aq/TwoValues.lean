import Upq.Aq.DeterminantReturn

/-! # Two possible sums determine the pairing of the endpoints

This gives a second proof of Lemma 22.1. After cancelling common
pairs, each endpoint would have to occur with both possible partners.
Their two reflections generate a nontrivial translation. -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {L : Multiset ℤ} {A : Order q}

namespace PairSums
open Multiset

def Either (D : Rows) (a b : ℤ) : Prop :=
  ∀ u ∈ D, u.u + u.v = a ∨ u.u + u.v = b

def At (u : Angular.Row) (t : ℤ) : Prop := u.u = t ∨ u.v = t

theorem incident {t : ℤ} (h : t ∈ endpoints D) : ∃ u ∈ D, At u t := by
  rcases mem_add.mp h with h|h
  · obtain ⟨u,hu,e⟩ := mem_map.mp h
    exact ⟨u,hu,.inl e⟩
  · obtain ⟨u,hu,e⟩ := mem_map.mp h
    exact ⟨u,hu,.inr e⟩

theorem partner {u : Angular.Row} {t : ℤ} (hu : u ∈ D) (ht : At u t) :
    u.u + u.v - t ∈ endpoints D := by
  rcases ht with rfl|rfl
  · rw [add_sub_cancel_left]
    exact mem_add.mpr (.inr (mem_map_of_mem _ hu))
  · rw [add_sub_cancel_right]
    exact mem_add.mpr (.inl (mem_map_of_mem _ hu))

theorem common (he : endpoints D = endpoints S) (hd : Either D a b)
    (hs : Either S a b) (hn : D ≠ 0) : ∃ u ∈ D, u ∈ S := by
  by_contra! h
  have reflect (t : ℤ) (ht : t ∈ endpoints D) :
      a ≠ b ∧ a-t ∈ endpoints D ∧ b-t ∈ endpoints D := by
    obtain ⟨u,hu,htu⟩ := incident ht
    obtain ⟨v,hv,htv⟩ := incident (show t ∈ endpoints S by rwa [← he])
    have hne : u.u+u.v ≠ v.u+v.v := by
      intro e
      have hu' := u.valid
      have hv' := v.valid
      have heq : u = v := Angular.Row.ext (by unfold At at *; omega) (by unfold At at *; omega)
      exact h u hu (heq.symm ▸ hv)
    have h₁ := partner hu htu
    have h₂ := partner hv htv
    rw [← he] at h₂
    rcases hd _ hu with e|e <;> rcases hs _ hv with f|f <;>
      rw [e] at h₁ <;> rw [f] at h₂
    · omega
    · exact ⟨by omega,h₁,h₂⟩
    · exact ⟨by omega,h₂,h₁⟩
    · omega
  have hm : endpoints D ≠ 0 := by
    obtain ⟨u,hu⟩ := exists_mem_of_ne_zero hn
    intro hz
    have ht := partner hu (t := u.u) (.inl rfl)
    simp [hz] at ht
  obtain ⟨t,ht,ht'⟩ := exists_max_image _root_.id hm
  obtain ⟨hab,h₁,h₂⟩ := reflect t ht
  have e₁ := ht' _ (reflect _ h₁).2.2
  have e₂ := ht' _ (reflect _ h₂).2.1
  simp only [id_eq] at e₁ e₂
  omega

theorem unique (he : endpoints D = endpoints S) (hd : Either D a b) (hs : Either S a b) :
    D = S := by
  induction D using Multiset.strongInductionOn generalizing S
  rename_i D ih
  by_cases h : D = 0
  · have hc := congrArg card he
    simp only [endpoints,card_add,card_map,h,card_zero] at hc
    rw [h,card_eq_zero.mp (show S.card = 0 by omega)]
  obtain ⟨u,hu,hv⟩ := common he hd hs h
  obtain ⟨D',rfl⟩ := exists_cons_of_mem hu
  obtain ⟨S',rfl⟩ := exists_cons_of_mem hv
  have e : endpoints D' = endpoints S' := by
    simpa only [endpoints,map_cons,cons_add,add_cons,cons_inj_right] using he
  have hr := ih D' (lt_cons_self _ _) e
    (fun v hv ↦ hd v (mem_cons_of_mem hv)) (fun v hv ↦ hs v (mem_cons_of_mem hv))
  rw [hr]


end PairSums

/-! ## Identification by two allowed entries in an invariant weight -/

def TwoValues (G : UnitaryPair p q) (X : Representations.{0} G.pair) (a b : ℤ) : Prop :=
  ∀ γ, ContainsLower G X γ → ∀ i, γ i = a ∨ γ i = b

theorem Represents.contains (h : Represents G X D r) (ha : A.Presents D) :
    ContainsLower G X (Angular.translate A.γ r) := by
  obtain ⟨U⟩ := h.2 A ha
  obtain ⟨M,hm,x,S,hs,hpos,_⟩ := U.lowest ha
  refine ⟨M.twist r,hm.twist r,S,fun hz ↦ ?_,?_⟩
  · change S = 0 at hz
    simp [hz] at hpos
  rintro ⟨i,j⟩ v
  symm
  let R : M.V →ₗ[ℂ] (W G X).V := S
  have he : (W G X).D i j (R v) - (if i = j then (r:ℂ) else 0) • R v = R (M.E i j v) :=
    (U.lower hs (i,j) v).symm
  change (W G X).D i j (R v) = R ((M.twist r).E i j v)
  rw [Space.twist_apply,map_add,map_smul]
  exact sub_eq_iff_eq_add.mp he

theorem TwoValues.pairs (h : TwoValues G X a b) (hr : Represents G X D r) :
    PairSums.Either D (a-r) (b-r) := by
  obtain ⟨A,ha⟩ := order_of_card hr.1
  intro u hu
  rw [← ha.1,Order.rows] at hu
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hu
  have he := h _ (hr.contains ha) i
  change (A.row i).u + (A.row i).v + r = a ∨ (A.row i).u + (A.row i).v + r = b at he
  omega

/-- Use one common enlargement for any two modules of the given spectrum. -/
theorem enlarged_list {m h : ℕ} (hm : q < m) (hh : p+2*m = q+h)
    (hw : Window q h (enlarged (p+q) m (-(q:ℤ)) L))
    (hn : 0 < p+q) (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hl : Spectrum G X L) (hu : Nontrivial (W G X).V) :
    ∃ T, Represents G X T (origin p q) ∧
      enlarged (p+q) m (-(q:ℤ)) L =
        translateEntries (-(-((p:ℤ)+m))) (endpoints T) + string (q:ℤ) h := by
  obtain ⟨H,V,T,⟨f⟩,ht,hev,hF⟩ := upper_factor hm hh hw hn hc hi hl hu
  refine ⟨T,⟨ht,fun A ha ↦ ?_⟩,hev⟩
  obtain ⟨F⟩ := hF _ ha
  obtain ⟨U⟩ := F.correspondence ha
  exact ⟨(f.adjust _).transport U⟩

theorem two_values (hn : 0 < p+q)
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hl : Spectrum G X L)
    (hx : Nontrivial (W G X).V) (ha : TwoValues G X a b)
    (hd : Y.IsHarishChandra) (hj : Y.IsIrreducible) (hm : Spectrum G Y L)
    (hy : Nontrivial (W G Y).V) (hb : TwoValues G Y a b) :
    Nonempty (X ≅ Y) := by
  obtain ⟨m,h,hm',hh,hw⟩ := window_exists p q L
  obtain ⟨D,hD,eD⟩ := enlarged_list hm' hh hw hn hc hi hl hx
  obtain ⟨S,hS,eS⟩ := enlarged_list hm' hh hw hn hd hj hm hy
  have he := translateEntries_inj _ (add_right_cancel (eD.symm.trans eS))
  have h := PairSums.unique he (ha.pairs hD) (hb.pairs hS)
  subst S
  exact hD.unique hS hc hi hd hj

end Upq.Aq

end
