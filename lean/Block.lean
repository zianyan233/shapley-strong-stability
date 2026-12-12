import Locks
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame
open Node
variable {X T : Type} [Fintype X] [Fintype T]
variable {D : Test X T} {S : Finset (Node X T)} {P Q : Setoid (Node X T)}
variable {q : Option T} {x : X}

variable {v : X → Bool} {H : Finset (Node X T)}
structure Shift (D : Test X T) (v : X → Bool) (Q : Setoid (Node X T))
    (H : Finset (Node X T)) : Prop where
  keep : Keeps (initial D v) Q H
  improves : ∀ i ∈ H, D.sc i (cell (initial D v) i) < D.sc i (cell Q i)

variable (h : Shift D v Q H)
include h

theorem Shift.safe : D.valid Q :=
  clean_move (start_valid D v) (start_nonneg D v) h.keep h.improves

theorem Shift.pin_fixed (x : X) : pin x ∉ H ∧ key (D.forbid v x) ∉ H := by
  have hv := h.safe
  constructor
  · intro ht
    have hi := h.improves _ ht
    rw [start_pin,(locked_pay D v x).1] at hi
    exact not_lt_of_ge (pin_cap (hv _) (self_cell _ _)) hi
  · intro ht
    have hi := h.improves _ ht
    rw [start_tag,(locked_pay D v x).2] at hi
    exact not_lt_of_ge (key_cap (hv _) (self_cell _ _)) hi

theorem Shift.bound (x : X) : cell Q (pin x) = {pin x,key (D.forbid v x)} := by
  obtain ⟨hp,hk⟩ := h.pin_fixed x
  have hh := (h.keep _ hp _ hk).mp (by simp [start_pin])
  rcases pin_set (h.safe _) (self_cell Q (pin x)) with e|⟨d,e⟩
  · simp [e] at hh
  · have he : D.forbid v x = some (D.bit (x,d)) := by simpa [e] using hh
    rw [e,he]

theorem Shift.bound_key (x : X) :
    cell Q (key (D.forbid v x)) = {pin x,key (D.forbid v x)} := by
  rw [cell_eq (show key (D.forbid v x) ∈ cell Q (pin x) by simp [h.bound x]),h.bound x]

theorem Shift.bound_pal (hh : Held D v q) : cell Q (pal q) = {pal q} := by
  rcases pal_set (h.safe _) (self_cell Q (pal q)) with e|e
  · exact e
  · obtain ⟨x,rfl⟩ := hh
    have ht : key (D.forbid v x) ∈ cell Q (pal (D.forbid v x)) := by simp [e]
    have he := cell_symm ht
    simp [h.bound_key x] at he

theorem Shift.free : Free D Q v := by
  intro r hn x hx
  have hm := cell_symm hx
  rw [h.bound x] at hm
  exact hn ⟨x,by simpa using hm⟩

theorem Shift.pal_fixed (hh : ¬ Held D v q) : pal q ∉ H := by
  intro ht
  have hi := h.improves _ ht
  rw [start_free hh,(pal_pay D q).1] at hi
  exact not_lt_of_ge (pal_cap (h.safe _) (self_cell _ _)) hi

theorem Shift.fund : D.funded Q := by
  intro r
  by_cases hr : Held D v r
  · obtain ⟨x,rfl⟩ := hr
    rw [h.bound_key x,(locked_pay D v x).2]
    exact (D.fees _).2.le
  · by_cases hm : key r ∈ H
    · have hi := h.improves _ hm
      rw [start_unheld hr,(pal_pay D r).2] at hi
      exact hi.le
    · have gh := (h.keep _ hm _ (h.pal_fixed hr)).mp (by simp [start_unheld hr])
      rw [same_pal (h.safe _) gh (self_cell _ _),(pal_pay D r).2]

theorem Shift.gates (hb : b ∈ cell Q a) : 0 ≤ D.sc a (cell Q a) ∨ 0 ≤ D.sc b (cell Q a) := by
  by_cases ha : a ∈ H
  · exact Or.inl ((start_nonneg D v a).trans (h.improves a ha).le)
  by_cases h' : b ∈ H
  · right
    rw [← cell_eq hb]
    exact (start_nonneg D v b).trans (h.improves b h').le
  have hh := (h.keep _ ha _ h').mpr hb
  simp [start_a] at hh

theorem Shift.apart_of (hw : D.win v) : apart Q := by
  intro hb
  obtain ⟨_,hl⟩ := funded_gate h.safe h.fund (self_cell Q a) hb (h.gates hb)
  refine hw ⟨_,real_clique (h.safe a),hl,?_⟩
  intro x hx
  have he : key (D.forbid v x) ∈ cell Q a := real_member.mp hx
  have hu := cell_symm he
  simp [h.bound_key x] at hu

theorem Shift.empty (hw : D.win v) : ¬ H.Nonempty := by
  have sep := h.apart_of hw
  obtain ⟨ea,eb⟩ := isolates h.safe h.fund sep
  rintro ⟨i,hi⟩
  have hg := h.improves i hi
  cases i with
  | a => rw [start_a,ea] at hg; exact lt_irrefl _ hg
  | b => rw [start_b,eb] at hg; exact lt_irrefl _ hg
  | pin x => exact (h.pin_fixed x).1 hi
  | pal r =>
    by_cases hr : Held D v r
    · rw [start_held hr,h.bound_pal hr] at hg; exact lt_irrefl _ hg
    · exact h.pal_fixed hr hi
  | key r =>
    by_cases hr : Held D v r
    · obtain ⟨x,rfl⟩ := hr; exact (h.pin_fixed x).2 hi
    · rw [start_unheld hr,(pal_pay D r).2,unmatched_pay h.safe h.fund sep (h.free _ hr)] at hg
      exact lt_irrefl _ hg

omit h in
theorem construct (hw : D.win v) : Stable D.sc (initial D v) :=
  fun _ _ _ hn hk hg => Shift.empty ⟨hk,hg⟩ hw hn

omit h in
theorem prescribed (D : Test X T) (v : X → Bool) :
    ShStable D.tu (initial D v) ↔ D.win v := by
  rw [pair_iff D.wt D.sym D.zero]
  exact ⟨fun hp => no_escape hp (start_clear D v),construct⟩

omit h in
theorem existence (D : Test X T) :
    (∃ P, ShStable D.tu P) ↔ ∃ v, D.win v := by
  constructor
  · rintro ⟨P,hp⟩
    exact extract ((pair_iff D.wt D.sym D.zero P).mp hp)
  · rintro ⟨v,hv⟩
    exact ⟨initial D v,(prescribed D v).mpr hv⟩

#print axioms Shift.fund
#print axioms Shift.apart_of
#print axioms Shift.empty
#print axioms prescribed
#print axioms existence
end Hed.PairGame
