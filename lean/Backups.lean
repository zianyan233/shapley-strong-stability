import Signed
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame
open Node
variable {X T : Type} [Fintype X] [Fintype T]
variable {D : Test X T} {S : Finset (Node X T)} {P Q : Setoid (Node X T)}
variable {q : Option T} {x : X}

omit [Fintype X] [Fintype T] in
theorem pal_set (hs : D.clean S) (h : pal q ∈ S) :
    S = {pal q} ∨ S = {pal q, key q} := by
  have hh (i : Node X T) (hi : i ∈ S) : i = pal q ∨ i = key q := by
    have := hs _ h i hi
    cases i <;> simp [Test.ok] at this ⊢ <;> exact this.symm
  by_cases ht : key q ∈ S
  · right; ext i; simp only [mem_insert,mem_singleton]
    exact ⟨hh i,fun e => e.elim (fun en => en ▸ h) (fun en => en ▸ ht)⟩
  · left; ext i; simp only [mem_singleton]
    exact ⟨fun hi => (hh i hi).resolve_right (fun e => ht (e ▸ hi)), fun e => e ▸ h⟩

omit [Fintype X] [Fintype T] in
theorem pin_set (hs : D.clean S) (h : pin x ∈ S) :
    S = {pin x} ∨ ∃ d, S = {pin x,key (some (D.bit (x,d)))} := by
  have hh (i : Node X T) (hi : i ∈ S) :
      i = pin x ∨ ∃ d, i = key (some (D.bit (x,d))) := by
    have ho := hs _ h i hi
    cases i with
    | key q =>
      obtain ⟨d,e⟩ := ho
      exact .inr ⟨d,by rw [e]⟩
    | pin y => exact .inl (by have : x = y := ho; rw [this])
    | _ => exact False.elim ho
  by_cases ht : ∃ d, key (some (D.bit (x,d))) ∈ S
  · obtain ⟨d,hd⟩ := ht
    right; refine ⟨d,?_⟩
    ext i
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hi
      rcases hh i hi with hi'|⟨e,he⟩
      · exact .inl hi'
      right
      subst i
      have hu : d = e := by
        have hc : D.edge (D.bit (x,d)) (D.bit (x,e)) := hs _ hd _ hi
        cases d <;> cases e
        · rfl
        · exact (D.conflict x (D.flip _ _ hc)).elim
        · exact (D.conflict x hc).elim
        · rfl
      rw [hu]
    · rintro (rfl|rfl) <;> assumption
  · left
    ext i
    simp only [mem_singleton]
    constructor
    · intro hi
      rcases hh i hi with h'|⟨d,rfl⟩
      · exact h'
      exact (ht ⟨d,hi⟩).elim
    · rintro rfl; exact h

omit [Fintype X] [Fintype T] in
theorem same_pal (hs : D.clean S) (h : pal q ∈ S) (ht : key q ∈ S) :
    S = {pal q,key q} := by
  rcases pal_set hs h with e|e
  · simp [e] at ht
  · exact e

theorem pal_pay (D : Test X T) (q : Option T) :
    D.sc (pal q) {pal q,key q} = D.rent q ∧ D.sc (key q) {pal q,key q} = D.rent q := by
  simp [Test.sc,pairScore,Test.wt,Test.ok,Test.raw]
  all_goals cases q <;> simp [D.reflex]

theorem pin_pay (D : Test X T) (x : X) (d : Bool) :
    D.sc (pin x) {pin x,key (some (D.bit (x,d)))} = D.R ∧
    D.sc (key (some (D.bit (x,d)))) {pin x,key (some (D.bit (x,d)))} = D.R := by
  have ht : D.tag x (some (D.bit (x,d))) := ⟨d,rfl⟩
  simp [Test.sc,pairScore,Test.wt,Test.ok,Test.raw,ht,D.reflex]

theorem pin_cap (hs : D.clean S) (h : pin x ∈ S) : D.sc (pin x) S ≤ D.R := by
  rcases pin_set hs h with e|⟨d,e⟩
  · rw [e,D.alone]
    have := D.big; unfold Test.R; omega
  · rw [e,(pin_pay D x d).1]

theorem pal_cap (hs : D.clean S) (h : pal q ∈ S) : D.sc (pal q) S ≤ D.rent q := by
  rcases pal_set hs h with e|e
  · rw [e,D.alone]
    have := D.big; have := D.fees q; omega
  · rw [e,(pal_pay D q).1]

theorem fund_stable (hp : Stable D.sc P) : D.funded P := by
  intro q
  have hs := clean_stable hp
  by_contra! h
  have hh : cell P (pal q) = {pal q} := by
    rcases pal_set (hs _) (self_cell P (pal q)) with e|e
    · exact e
    have he : key q ∈ cell P (pal q) := by simp [e]
    rw [cell_eq he,e,(pal_pay D q).2] at h
    exact (lt_irrefl _ h).elim
  refine no_core hp (S := {pal q,key q}) ⟨_,mem_insert_self _ _⟩ ?_
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · rw [hh,D.alone,(pal_pay D q).1]
    have := D.big; have := D.fees q; omega
  · rwa [(pal_pay D q).2]

def bare (S : Finset (Node X T)) := (∀ q, pal q ∉ S) ∧ (∀ x, pin x ∉ S)

omit [Fintype X] [Fintype T] in
theorem bare_a (hs : D.clean S) (h : a ∈ S) : bare S :=
  ⟨fun _ e => hs _ h _ e,fun _ e => hs _ h _ e⟩

omit [Fintype X] [Fintype T] in
theorem bare_b (hs : D.clean S) (h : b ∈ S) : bare S :=
  ⟨fun _ e => hs _ h _ e,fun _ e => hs _ h _ e⟩

omit [Fintype X] [Fintype T] in
theorem key_shape (hs : D.clean S) (h : key q ∈ S) :
    bare S ∨ S = {pal q,key q} ∨ ∃ x d, q = some (D.bit (x,d)) ∧ S = {pin x,key q} := by
  by_cases hc : bare S
  · exact .inl hc
  right
  unfold bare at hc
  by_cases hm : ∀ t, pal t ∉ S
  · obtain ⟨x,hx⟩ := not_forall_not.mp (fun he => hc ⟨hm,he⟩)
    rcases pin_set hs hx with e|⟨d,e⟩
    · simp [e] at h
    · have he : q = some (D.bit (x,d)) := by simpa [e] using h
      exact .inr ⟨x,d,he,by rw [he]; exact e⟩
  · obtain ⟨t,ht⟩ := not_forall_not.mp hm
    have he : t = q := hs _ ht _ h
    subst t
    exact .inl (same_pal hs ht h)

#print axioms fund_stable
#print axioms key_shape
end Hed.PairGame
