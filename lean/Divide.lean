import Tally
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame
open Node
variable {X T : Type} [Fintype X] [Fintype T]
variable {D : Test X T} {S : Finset (Node X T)} {P Q : Setoid (Node X T)}
variable {q : Option T} {x : X}

def apart (P : Setoid (Node X T)) := b ∉ cell P a

theorem apart_cell {i : Node X T} (he : apart P) (ha : a ∈ cell P i) (hb : b ∈ cell P i) :
    False := he (by rwa [cell_eq ha])

omit [Fintype X] [Fintype T] in
theorem add_extra (hs : D.clean S) (h : bare S) : D.clean (insert (key none) S) := by
  have he (i : Node X T) (hi : i ∈ S) : D.ok (key none) i := by
    cases i with
    | pal r => exact (h.1 r hi).elim
    | pin x => exact (h.2 x hi).elim
    | key r => cases r <;> trivial
    | _ => trivial
  intro i hi j hj
  simp only [mem_insert] at hi hj
  rcases hi with rfl|hi <;> rcases hj with rfl|hj
  · exact D.ok_refl _
  · exact he j hj
  · exact (D.ok_swap _ _).mpr (he i hi)
  · exact hs i hi j hj

theorem entry_gain (hs : D.clean S) (ha : a ∈ S) (hb : b ∈ S) :
    D.rent none < D.sc (key none) (insert (key none) S) := by
  have h := add_extra hs (bare_a hs ha)
  have ha' : a ∈ insert (key none) S := mem_insert_of_mem ha
  have hb' : b ∈ insert (key none) S := mem_insert_of_mem hb
  rw [bare_extra h (bare_a h ha') (mem_insert_self _ _),fee,if_pos ha',if_pos hb',Test.rent]
  have hl := card_le_univ (realKeys (insert (key none) S))
  unfold Test.W
  omega

theorem outside (h : D.clean S) (ha : a ∉ S) (hb : b ∉ S) (hx : key none ∈ S) :
    D.sc (key none) S ≤ D.rent none := by
  rcases key_shape h hx with g|e|⟨x,d,e,_⟩
  · have he := bare_cap h g hx
    rw [fee,if_neg ha,if_neg hb] at he
    have := D.big
    have := D.fees none
    omega
  · rw [e,(pal_pay D none).2]
  · cases e

theorem stable_apart (hp : Stable D.sc P) : apart P := by
  have v := clean_stable hp
  have f := fund_stable hp
  intro hb
  have ha := self_cell P a
  have lo := floor_pay hp a
  rw [D.alone] at lo
  have hh := (funded_gate v f ha hb (Or.inl lo)).1
  have na : a ∉ cell P (key none) := fun e => hh (cell_symm e)
  have nb : b ∉ cell P (key none) := by
    intro e
    exact hh (by rw [← cell_eq hb]; exact cell_symm e)
  have he := outside (v _) na nb (self_cell _ _)
  exact not_lt_of_ge ((no_entry hp (key none) a).trans he) (entry_gain (v a) ha hb)

theorem isolates (v : D.valid P) (f : D.funded P) (sep : apart P) :
    cell P a = {a} ∧ cell P b = {b} := by
  have hkey (i : Node X T) (h : bare (cell P i)) (r : Option T) (hr : key r ∈ cell P i) : False := by
    have e := f r
    rw [cell_eq hr] at e
    obtain ⟨ha,hb⟩ := need_both (v _) h hr e
    exact apart_cell sep ha hb
  constructor
  · have h := bare_a (v a) (self_cell _ _)
    ext i
    rw [mem_singleton]
    constructor
    · intro hi
      cases i with
      | a => rfl
      | b => exact (sep hi).elim
      | key r => exact (hkey _ h r hi).elim
      | pal r => exact (h.1 r hi).elim
      | pin x => exact (h.2 x hi).elim
    · rintro rfl; exact self_cell _ _
  · have h := bare_b (v b) (self_cell _ _)
    ext i
    rw [mem_singleton]
    constructor
    · intro hi
      cases i with
      | b => rfl
      | a => exact (sep (cell_symm hi)).elim
      | key r => exact (hkey _ h r hi).elim
      | pal r => exact (h.1 r hi).elim
      | pin x => exact (h.2 x hi).elim
    · rintro rfl; exact self_cell _ _

theorem unmatched_pay (v : D.valid P) (f : D.funded P) (sep : apart P)
    (hq : ∀ x, pin x ∉ cell P (key q)) : D.sc (key q) (cell P (key q)) = D.rent q := by
  rcases key_shape (v _) (self_cell P (key q)) with h|e|⟨x,d,_,e⟩
  · obtain ⟨ha,hb⟩ := need_both (v _) h (self_cell _ _) (f q)
    exact (apart_cell sep ha hb).elim
  · rw [e,(pal_pay D q).2]
  · exact (hq x (by simp [e])).elim

#print axioms stable_apart
#print axioms isolates
#print axioms unmatched_pay
end Hed.PairGame
