import Block
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame.SAT

variable {X Y C : Type}
abbrev CNF (X Y C : Type) := C → Fin 3 → (X ⊕ Y) × Bool
abbrev Slot (X C : Type) := X ⊕ C ⊕ Bool
abbrev Item (X C : Type) := (X × Bool) ⊕ (C × Fin 3) ⊕ Bool

def Satisfies (φ : CNF X Y C) (v : X → Bool) (u : Y → Bool) : Prop :=
  ∀ c, ∃ j, Sum.elim v u (φ c j).1 = (φ c j).2

def slot : Item X C → Slot X C
  | .inl (x,_) => .inl x
  | .inr (.inl (c,_)) => .inr (.inl c)
  | .inr (.inr r) => .inr (.inr r)

def need (φ : CNF X Y C) : Item X C → (X ⊕ Y) → Bool → Prop
  | .inl (x,b),t,d => (.inl x,b) = (t,d)
  | .inr (.inl (c,j)),t,d => φ c j = (t,d)
  | .inr (.inr _),_,_ => False

def compatible (φ : CNF X Y C) (s t : Item X C) : Prop :=
  (slot s = slot t → s = t) ∧ ∀ r b d, need φ s r b → need φ t r d → b = d

theorem same (φ : CNF X Y C) (s : Item X C) : compatible φ s s := by
  refine ⟨fun _ => rfl,?_⟩
  intro r b d hb hd
  rcases s with ⟨x,e⟩|⟨c,j⟩|t
  · exact congrArg Prod.snd (hb.symm.trans hd)
  · exact congrArg Prod.snd (hb.symm.trans hd)
  · exact hb.elim

variable [Fintype X] [Fintype C]
def graph (φ : CNF X Y C) : Test X (Item X C) where
  edge := compatible φ
  reflex := same φ
  flip := fun _ _ h => ⟨fun e => (h.1 e.symm).symm,fun r b d hb hd => (h.2 r d b hd hb).symm⟩
  bit := Sum.inl
  inject := fun _ _ e => Sum.inl.inj e
  conflict := by
    intro x h
    have hh := h.1 rfl
    cases hh
  k := Fintype.card (Slot X C)
  low := by simp only [Slot,Fintype.card_sum,Fintype.card_bool]; omega

theorem number (φ : CNF X Y C) :
    (graph φ).k = Fintype.card X + Fintype.card C + 2 ∧
    Fintype.card (Item X C) = 2 * Fintype.card X + 3 * Fintype.card C + 2 := by
  simp only [graph,Slot,Item,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

def chooseItem (v : X → Bool) (j : C → Fin 3) : Slot X C → Item X C
  | .inl x => .inl (x,v x)
  | .inr (.inl c) => .inr (.inl (c,j c))
  | .inr (.inr r) => .inr (.inr r)

omit [Fintype X] [Fintype C] in
theorem slot_choose (v : X → Bool) (j : C → Fin 3) (s : Slot X C) :
    slot (chooseItem v j s) = s := by rcases s with x|c|r <;> rfl

omit [Fintype X] [Fintype C] in
theorem choice_good {φ : CNF X Y C} {v : X → Bool} {u : Y → Bool} {j : C → Fin 3}
    (h : ∀ c, Sum.elim v u (φ c (j c)).1 = (φ c (j c)).2)
    (s : Slot X C) (r : X ⊕ Y) (b : Bool) (e : need φ (chooseItem v j s) r b) :
    Sum.elim v u r = b := by
  rcases s with x|c|d
  · change (Sum.inl x,v x) = (r,b) at e
    cases e
    rfl
  · change φ c (j c) = (r,b) at e
    have hh := h c
    rwa [e] at hh
  · exact e.elim

variable {φ : CNF X Y C} {v : X → Bool}
theorem build {u : Y → Bool} (h : Satisfies φ v u) : ¬ (graph φ).win v := by
  intro hw
  choose j hj using h
  let R := univ.image (chooseItem v j)
  have inj : Function.Injective (chooseItem v j) := Function.LeftInverse.injective (slot_choose v j)
  refine hw ⟨R,?_,?_,?_⟩
  · intro p hp q hq
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    obtain ⟨s,_,rfl⟩ := mem_image.mp hq
    constructor
    · intro e
      rw [slot_choose,slot_choose] at e
      rw [e]
    · intro t b d hb hd
      exact (choice_good hj r t b hb).symm.trans (choice_good hj s t d hd)
  · unfold R
    rw [card_image_of_injective _ inj,card_univ]
    exact le_refl _
  · intro x hx
    obtain ⟨s,_,he⟩ := mem_image.mp hx
    change chooseItem v j s = Sum.inl (x,!(v x)) at he
    have he' := congrArg slot he
    rw [slot_choose] at he'
    change s = Sum.inl x at he'
    subst s
    simp [chooseItem] at he

theorem fill {R : Finset (Item X C)} (hs : (graph φ).clique R)
    (hk : (graph φ).k ≤ R.card) (s : Slot X C) : ∃ t ∈ R, slot t = s := by
  have inj : Set.InjOn slot (↑R : Set (Item X C)) :=
    fun t ht u hu e => (hs _ ht _ hu).1 e
  have he : R.image slot = univ := by
    apply eq_univ_of_card
    apply le_antisymm (card_le_univ _)
    rw [card_image_of_injOn inj]
    exact hk
  exact mem_image.mp (by rw [he]; exact mem_univ s)

theorem read {R : Finset (Item X C)} (hs : (graph φ).clique R)
    (hk : (graph φ).k ≤ R.card) (ho : ∀ x, (graph φ).bit (x,!(v x)) ∉ R) :
    ∃ u, Satisfies φ v u := by
  have hx (x : X) : Sum.inl (x,v x) ∈ R := by
    obtain ⟨t,ht,e⟩ := fill hs hk (Sum.inl x)
    rcases t with ⟨y,d⟩|⟨c,j⟩|b
    · have he : y = x := Sum.inl.inj e
      subst y
      have ed : d = v x := by
        by_contra hd
        have hn : d = (!(v x)) := by cases d <;> cases hh : v x <;> simp_all
        rw [hn] at ht
        exact ho x ht
      rwa [← ed]
    · cases e
    · cases e
  let u : Y → Bool := fun y => decide (∃ t ∈ R, need φ t (.inr y) true)
  have truth (t : Item X C) (ht : t ∈ R) (r : X ⊕ Y) (d : Bool) (h : need φ t r d) :
      Sum.elim v u r = d := by
    rcases r with x|y
    · exact (hs _ (hx x) _ ht).2 _ _ _ rfl h
    · cases d with
      | true => exact decide_eq_true ⟨_,ht,h⟩
      | false =>
        apply decide_eq_false
        rintro ⟨s,h',he⟩
        cases (hs _ h' _ ht).2 _ _ _ he h
  refine ⟨u,fun c => ?_⟩
  obtain ⟨t,ht,e⟩ := fill hs hk (Sum.inr (Sum.inl c))
  rcases t with ⟨x,b⟩|⟨d,j⟩|r
  · cases e
  · have hd : d = c := Sum.inl.inj (Sum.inr.inj e)
    subst d
    exact ⟨j,truth _ ht _ _ rfl⟩
  · cases e

theorem unsat_iff (φ : CNF X Y C) (v : X → Bool) :
    (graph φ).win v ↔ ∀ u, ¬ Satisfies φ v u := by
  constructor
  · exact fun hw _ h => build h hw
  · rintro h ⟨R,hs,hk,ho⟩
    obtain ⟨u,hu⟩ := read hs hk ho
    exact h u hu

theorem specified_shapley (φ : CNF X Y C) (v : X → Bool) :
    ShStable (graph φ).tu (initial (graph φ) v) ↔ ∀ u, ¬ Satisfies φ v u :=
  (prescribed _ _).trans (unsat_iff _ _)

theorem exists_shapley (φ : CNF X Y C) :
    (∃ P, ShStable (graph φ).tu P) ↔ ∃ v, ∀ u, ¬ Satisfies φ v u :=
  (existence _).trans (exists_congr (unsat_iff φ))

#print axioms number
#print axioms unsat_iff
#print axioms specified_shapley
#print axioms exists_shapley
end Hed.PairGame.SAT
