import Upq.Aq.PairCoordinates

/-! # Changing the common origin of a list of pairs -/

noncomputable section
open ClassicalFPP Multiset
namespace Upq.Aq
open Angular

variable {D : Blocks} {p q h : ℕ} {L : Multiset ℤ} {T : Rows} {r d : ℤ}

def Bounded (T : Rows) (r : ℤ) (h : ℕ) : Prop :=
  ∀ x ∈ T, |x.γ+r| < (h:ℤ)

theorem Bounded.angular {A : Order q} (hb : Bounded T r h) (ha : A.Presents T) :
    ∀ i, |Angular.translate A.γ r i| ≤ (h:ℤ) := by
  intro i
  apply le_of_lt
  apply hb (A.row i)
  rw [← ha.1]
  exact mem_map.mpr ⟨i,by simp,rfl⟩

theorem order_of_card (ht : T.card = q) : ∃ A : Order q, A.Presents T := by
  subst q
  exact Angular.presentation T

@[simp] theorem translate_string (a b : ℤ) (m : ℕ) :
    translateEntries a (string b m) = string (b+a) m := by
  rw [translateEntries,string,map_map,string]
  exact map_congr rfl fun _ _ ↦ by dsimp; omega

@[simp] theorem translate_twice (a b : ℤ) (L : Multiset ℤ) :
    translateEntries a (translateEntries b L) = translateEntries (b+a) L := by
  simp [translateEntries,map_map,add_assoc]

@[simp] theorem translate_zero (L : Multiset ℤ) : translateEntries 0 L = L := by
  simp [translateEntries]

theorem scale (hshift : r + 2*d = 1 - (p+q:ℕ)) (x : Angular.Row) :
    Blocks.upValue (x.character r) = physical (p+q) (x.u - d) ∧
    Blocks.downValue (x.character r) = physical (p+q) (x.v - d) := by
  have hr : (r:ℝ) + 2*d = 1 - (↑(p+q:ℕ):ℝ) := by exact_mod_cast hshift
  simp only [Blocks.upValue,Blocks.downValue,Angular.Row.character,Angular.Row.radius,
    Angular.Row.diameter,Angular.Row.γ,physical,Int.cast_add,Int.cast_sub]
  constructor <;> linarith

theorem scale_pairs (hshift : r + 2*d = 1 - (p+q:ℕ)) :
    (ClassOf r T).map Blocks.upValue + (ClassOf r T).map Blocks.downValue =
      (translateEntries (-d) (endpoints T)).map (physical (p+q)) := by
  simp only [ClassOf,translateEntries,endpoints,map_map,map_add]
  congr 1
  · apply map_congr rfl
    exact fun x _ ↦ (scale hshift x).1
  · apply map_congr rfl
    exact fun x _ ↦ (scale hshift x).2

theorem Blocks.Saturated.identify (hs : D.Saturated h) (hv : D.Valid p q)
    (hd : D.Coordinates (p+q) L) (hp : p = q+h)
    (hshift : r + 2*d = 1 - (p+q:ℕ)) (he : ClassOf r T = D.paired) :
    T.card = q ∧ Bounded T r h ∧
    L = translateEntries (-d) (endpoints T) + string (q:ℤ) h := by
  refine ⟨?_,?_,?_⟩
  · simpa [ClassOf] using (congrArg Multiset.card he).trans (hs.centered.card hv)
  · intro x hx
    have hm : x.character r ∈ D.paired := he ▸ mem_map_of_mem _ hx
    obtain ⟨b,hb,i,hb'⟩ := paired_mem hm
    have h' : x.γ + r = b.twiceContent := congrArg Prod.fst hb'
    exact h'.symm ▸ hs.bound b hb
  · have hh := (signed (D := D) (fun b h ↦ (hv.2.2.2 b h).1)).symm.trans hd
    rw [hs.centered.full,hs.centered.none,steps_scaled hp,map_zero,add_zero,← he,scale_pairs hshift,
      ← map_add] at hh
    exact (map_injective (physical_inj (p+q))) hh.symm

/-- The integer r is twice the chosen origin and d translates
the integral indices of the infinitesimal character to list entries. -/
theorem integral_pairs (hv : D.Valid p q) (hd : D.Coordinates (p+q) L)
    (hp : p = q+h) (hw : Window q h L) (hshift : r + 2*d = 1 - (p+q:ℕ)) :
    ∃ T, T.card = q ∧ Bounded T r h ∧ ClassOf r T = D.paired ∧
      L = translateEntries (-d) (endpoints T) + string (q:ℤ) h := by
  obtain ⟨T,he⟩ := Blocks.parameters hv hd hshift
  obtain ⟨ht,hb,hl⟩ := (Blocks.saturate hv hd hp hw).identify hv hd hp hshift he
  exact ⟨T,ht,hb,he,hl⟩

end Upq.Aq
